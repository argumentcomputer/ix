import IxCCAiur.Compression.PipelineConsumer

/-! # Audit of the pipeline statements down to the IxVM consumer statements

Axiom pins and full-statement locks for the final statements of the pairing-wrapped pipeline
(`PipelineConsumer.ixvm_pipeline_consumer_sound_bn254`, `_bits`,
`ixvm_pipeline_consumer_sound_bls12381`), the composition theorems they instantiate
(`Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound`, `leaf_consumer_sound`) and the controls
on their hypotheses. The locks print every binder type, hypothesis and conclusion in full
(`pp.deepTerms`, `pp.proofs`), so no `⋯` stands for part of a statement.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.PipelineAudit

/-! ## Axiom pins -/

/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254

/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits

/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381

/-- info: 'IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one

/-- info: 'IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_honest

/-- info: 'IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one

/-- info: 'IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest

/-- info: 'IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all

/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial

/-- info: 'Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound

/-! ## Full-statement locks -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.funBinderTypes true
set_option pp.fieldNotation false

/--
info: @PipelineConsumer.ixvm_pipeline_consumer_sound_bn254 : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} {key : Ix.Cert.AiurCompression.AiurScsTerminalKey sha256}
  {arg : Ix.Cert.AiurCompression.TerminalArgument Ω} (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) ×
        Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : Ix.Cert.Compression.OuterRelation.BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P))
  (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr),
  Ix.Cert.AiurCompression.ManifestPinned sha256 (RunChain.ChainParamsBN254.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.ChainParamsBN254.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy (RunChain.ChainParamsBN254.manifest P)))) →
      RunChain.CompilerBridgesBN254 key arg P anch →
        ∀
          (hHonest :
            ∀ (ω : Ω),
              ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω)) (τOf ω))
          {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
          (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.AiurCompression.TerminalArgument.setting arg) PS D),
          (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
            ∀
              {BudQ :
                ℕ →
                  (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                        (Ix.Cert.Crypto.Setting.R (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                        Ix.Cert.Compression.Foreign.BN254Fr) →
                    Prop}
              {εQ : ℕ → ℝ},
              Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                ∀
                  {𝒜T :
                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                      Prop}
                  {εT : ℝ},
                  Ix.Cert.AiurCompression.PlonkBsb22KnowledgeSound key arg 𝒜T εT →
                    ∀
                      {𝒜43 :
                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                            (RunChain.Stmt43 ×
                              List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)) →
                          Prop}
                      {εI43 : ℝ},
                      ShplonkStageKs.ShplonkIopKnowledgeSound
                          (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                          (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                            hHonest)
                          𝒜43 εI43 →
                        ∀
                          {𝒜32 :
                            Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                (RunChain.Stmt32 ×
                                  List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)) →
                              Prop}
                          {εI32 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                                hHonest)
                              𝒜32 εI32 →
                            ∀
                              {𝒜21 :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                    ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                  Prop}
                              {ε21 : ℝ},
                              RunChain.Stage21KnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                  𝒜21 ε21 →
                                ∀
                                  {𝒜K :
                                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                        (KzgWire.ByteList × KzgWire.ByteList) →
                                      Prop}
                                  {εK : ℝ},
                                  RunChain.KzgBlake3CollisionResistant
                                      (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜K εK →
                                    ∀
                                      {𝒜B :
                                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                            (List UInt8 × List UInt8) →
                                          Prop}
                                      {εB : ℝ},
                                      RunChain.Blake3CollisionResistant
                                          (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜B εB →
                                        ∀
                                          {𝒜F :
                                            Ix.Cert.Crypto.Adversary
                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                (Option RunChain.FoldQuery) →
                                              Prop}
                                          {εF : ℝ},
                                          RunChain.FoldChallengeBoundBN254
                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                              (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch 𝒜F
                                              εF →
                                            ∀
                                              (rep43 rep32 :
                                                Ix.Cert.Crypto.Setting.SRS
                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                  List UInt8 ×
                                                      List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                    KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                              {𝒜 :
                                                Ix.Cert.Crypto.Adversary
                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                    (List UInt8 ×
                                                      List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                                                  Prop},
                                              RunChain.ChainClosureToRootBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B
                                                  𝒜F →
                                                ∀ (tQ43 tQ32 : ℕ),
                                                  (∀
                                                      (A :
                                                        Ix.Cert.Crypto.Adversary
                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                          (List UInt8 ×
                                                            List UInt8 ×
                                                              Ix.Cert.AiurCompression.TerminalArgument.Rep arg)),
                                                      𝒜 A →
                                                        BudQ tQ43
                                                          (Ix.Cert.Crypto.Adversary.run
                                                            (ShplonkStageKs.rootReduction Kz
                                                              (RunChain.view43BN254
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                                                anch g τOf hHonest)
                                                              (RunChain.adv43 P anch rep43 A)))) →
                                                    (∀
                                                        (A :
                                                          Ix.Cert.Crypto.Adversary
                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                            (List UInt8 ×
                                                              List UInt8 ×
                                                                Ix.Cert.AiurCompression.TerminalArgument.Rep arg)),
                                                        𝒜 A →
                                                          BudQ tQ32
                                                            (Ix.Cert.Crypto.Adversary.run
                                                              (ShplonkStageKs.rootReduction Kz
                                                                (RunChain.view32BN254
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P anch g τOf hHonest)
                                                                (RunChain.adv32 P anch rep32 A)))) →
                                                      ∀ {kA kV : CertiFri.P3.Wire.Key}
                                                        {sysV :
                                                          CertiFri.Stark.System CertiFri.P3.Goldilocks
                                                            CertiFri.P3.Digest}
                                                        {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
                                                        {idx : ℕ} {vkV : ByteArray}
                                                        (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
                                                        CertiFri.P3.Wire.decodeKey vkV = some kV →
                                                          CertiFri.Stark.Profile.keyChecksPinnedImported
                                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                CertiFri.Stark.Preset.binary vkV TV false true =
                                                              true →
                                                            CertiFri.P3.Wire.Key.toPinnedSystem kV = some sysV →
                                                              ∀
                                                                (childrenOf :
                                                                  {rootStmt :
                                                                      Aggr.AggrNodeStmt Address Address
                                                                        Ix.DynamicLink.EvalAssumption Address
                                                                        Ix.Cert.MultiStark.K
                                                                        Ix.DynamicLink.DynamicLinkStatement
                                                                        Ix.DynamicLink.LinkedCircuitEntry} →
                                                                    Ix.Cert.Aggr.AcceptedAggrTree
                                                                        (RunChain.ChainParamsBN254.sem P)
                                                                        (RunChain.ChainParamsBN254.batchClaim P)
                                                                        rootStmt →
                                                                      List Ix.Cert.Aggr.Recursion.ByteNode)
                                                                {𝒜R :
                                                                  Ix.Cert.Crypto.Adversary
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                                                    Prop}
                                                                {εR : ℝ},
                                                                RunChain.RootChildrenKnowledgeSound
                                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                      arg)
                                                                    P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                                    (PipelineConsumer.childOkVm kA kV) 𝒜R εR →
                                                                  ∀
                                                                    {𝒜L :
                                                                      Ix.Cert.Crypto.KsSpec.Adv
                                                                          (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                              arg)
                                                                            kA kV sysV TV) →
                                                                        Prop}
                                                                    {εL : ℝ},
                                                                    Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          kA kV sysV TV)
                                                                        𝒜L εL →
                                                                      (∀
                                                                          (A :
                                                                            Ix.Cert.Crypto.Adversary
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              (List UInt8 ×
                                                                                List UInt8 ×
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                                    arg)),
                                                                          𝒜 A → 𝒜R (RunChain.advRoot P A)) →
                                                                        ∀
                                                                          (A :
                                                                            Ix.Cert.Crypto.Adversary
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              (List UInt8 ×
                                                                                List UInt8 ×
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                                    arg)),
                                                                          𝒜 A →
                                                                            (∀
                                                                                (E :
                                                                                  Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P
                                                                                          Ix.Cert.Aggr.Recursion.ByteNode
                                                                                          childrenOf
                                                                                          (PipelineConsumer.childOkVm kA
                                                                                            kV)) ×
                                                                                      Ix.Cert.Crypto.KsSpec.Proof
                                                                                          (RunChain.ksRootC
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            P
                                                                                            Ix.Cert.Aggr.Recursion.ByteNode
                                                                                            childrenOf
                                                                                            (PipelineConsumer.childOkVm
                                                                                              kA kV)) ×
                                                                                        Ix.Cert.Crypto.KsSpec.Rep
                                                                                          (RunChain.ksRootC
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            P
                                                                                            Ix.Cert.Aggr.Recursion.ByteNode
                                                                                            childrenOf
                                                                                            (PipelineConsumer.childOkVm
                                                                                              kA kV)) →
                                                                                    Ix.Cert.Crypto.KsSpec.Wit
                                                                                      (RunChain.ksRootC
                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                          arg)
                                                                                        P
                                                                                        Ix.Cert.Aggr.Recursion.ByteNode
                                                                                        childrenOf
                                                                                        (PipelineConsumer.childOkVm kA
                                                                                          kV))),
                                                                                𝒜L
                                                                                  (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                    (RunChain.ksRootC
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P Ix.Cert.Aggr.Recursion.ByteNode
                                                                                      childrenOf
                                                                                      (PipelineConsumer.childOkVm kA
                                                                                        kV))
                                                                                    kA kV sysV TV
                                                                                    (fun
                                                                                        (x :
                                                                                          Ix.Cert.Crypto.KsSpec.Stmt
                                                                                            (RunChain.ksRootC
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              P
                                                                                              Ix.Cert.Aggr.Recursion.ByteNode
                                                                                              childrenOf
                                                                                              (PipelineConsumer.childOkVm
                                                                                                kA kV)))
                                                                                        (cs :
                                                                                          Ix.Cert.Crypto.KsSpec.Wit
                                                                                            (RunChain.ksRootC
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              P
                                                                                              Ix.Cert.Aggr.Recursion.ByteNode
                                                                                              childrenOf
                                                                                              (PipelineConsumer.childOkVm
                                                                                                kA kV))) =>
                                                                                      cs)
                                                                                    (RunChain.advRoot P A) E)) →
                                                                              (∀ (ω : Ω),
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.repValid
                                                                                    arg ω
                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                      (RunChain.advTerminal P A) ω)) →
                                                                                (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                    ShplonkAgm.AgmRep
                                                                                      (RunChain.ChainParamsBN254.M P) g
                                                                                      (τOf ω) Q
                                                                                      (rep43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)
                                                                                        Q)) →
                                                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                      ShplonkAgm.AgmRep
                                                                                        (RunChain.ChainParamsBN254.M P)
                                                                                        g (τOf ω) Q
                                                                                        (rep32
                                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            ω)
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω)
                                                                                          Q)) →
                                                                                    ∃ (E :
                                                                                      (List UInt8 × List UInt8) ×
                                                                                          List UInt8 × Unit →
                                                                                        List
                                                                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                                                                      (Ix.Cert.Crypto.prob
                                                                                          fun (ω : Ω) =>
                                                                                          Ix.Cert.AiurCompression.TerminalArgument.plonkVerify
                                                                                              arg ω
                                                                                              (Ix.Cert.AiurCompression.AiurScsTerminalKey.vkBytes
                                                                                                key)
                                                                                              (Ix.Cert.AiurCompression.terminalPublics
                                                                                                (Ix.Cert.AiurCompression.StatementPolicy.terminalDigest
                                                                                                  (RunChain.ChainParamsBN254.pol
                                                                                                    P)
                                                                                                  (Ix.Cert.AiurCompression.StageManifest.rootKeyPin
                                                                                                    (RunChain.ChainParamsBN254.manifest
                                                                                                      P))
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))))
                                                                                              (Prod.fst
                                                                                                (Prod.snd
                                                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                                                    A ω))) ∧
                                                                                            (¬(RunChain.L3RunNonRootConclusionBN254
                                                                                                    P
                                                                                                    (anch
                                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                          arg)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        A ω)) ∧
                                                                                                  RunChain.AcceptRoot P
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        (RunChain.advRoot
                                                                                                          P A)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          (RunChain.advRoot
                                                                                                            P A)
                                                                                                          ω)))) ∨
                                                                                              (¬∃ (rootStmt :
                                                                                                    Aggr.AggrNodeStmt
                                                                                                      Address Address
                                                                                                      Ix.DynamicLink.EvalAssumption
                                                                                                      Address
                                                                                                      Ix.Cert.MultiStark.K
                                                                                                      Ix.DynamicLink.DynamicLinkStatement
                                                                                                      Ix.DynamicLink.LinkedCircuitEntry)
                                                                                                    (t :
                                                                                                    Ix.Cert.Aggr.AcceptedAggrTree
                                                                                                      (RunChain.ChainParamsBN254.sem
                                                                                                        P)
                                                                                                      (RunChain.ChainParamsBN254.batchClaim
                                                                                                        P)
                                                                                                      rootStmt),
                                                                                                    RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                        P
                                                                                                        (Prod.fst
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P A)
                                                                                                              ω)))
                                                                                                        rootStmt ∧
                                                                                                      E
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P A)
                                                                                                              ω) =
                                                                                                          childrenOf t ∧
                                                                                                        ∀
                                                                                                          c ∈
                                                                                                            E
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (RunChain.advRoot
                                                                                                                  P A)
                                                                                                                ω),
                                                                                                          PipelineConsumer.childOkVm
                                                                                                            kA kV c) ∨
                                                                                                Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                  kA kV idx
                                                                                                  (E
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      (RunChain.advRoot
                                                                                                        P A)
                                                                                                      ω)))) ≤
                                                                                        εQ tQ43 + εQ tQ32 +
                                                                                            (εT + εI43 + εI32 + ε21 +
                                                                                                εR +
                                                                                              εL) +
                                                                                          (εK + εB + εF)
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254

/--
info: @PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} {key : Ix.Cert.AiurCompression.AiurScsTerminalKey sha256}
  {arg : Ix.Cert.AiurCompression.TerminalArgument Ω} (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) ×
        Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : Ix.Cert.Compression.OuterRelation.BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P))
  (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr),
  Ix.Cert.AiurCompression.ManifestPinned sha256 (RunChain.ChainParamsBN254.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.ChainParamsBN254.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy (RunChain.ChainParamsBN254.manifest P)))) →
      RunChain.CompilerBridgesBN254 key arg P anch →
        ∀
          (hHonest :
            ∀ (ω : Ω),
              ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω)) (τOf ω))
          {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
          (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.AiurCompression.TerminalArgument.setting arg) PS D),
          (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
            ∀
              {BudQ :
                ℕ →
                  (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                        (Ix.Cert.Crypto.Setting.R (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                        Ix.Cert.Compression.Foreign.BN254Fr) →
                    Prop},
              (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ fun (t : ℕ) => ↑t / 2 ^ 100) →
                ∀
                  {𝒜T :
                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                      Prop}
                  {εT : ℝ},
                  Ix.Cert.AiurCompression.PlonkBsb22KnowledgeSound key arg 𝒜T εT →
                    ∀
                      {𝒜43 :
                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                            (RunChain.Stmt43 ×
                              List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)) →
                          Prop}
                      {εI43 : ℝ},
                      ShplonkStageKs.ShplonkIopKnowledgeSound
                          (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                          (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                            hHonest)
                          𝒜43 εI43 →
                        ∀
                          {𝒜32 :
                            Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                (RunChain.Stmt32 ×
                                  List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)) →
                              Prop}
                          {εI32 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                                hHonest)
                              𝒜32 εI32 →
                            ∀
                              {𝒜21 :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                    ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                  Prop}
                              {ε21 : ℝ},
                              RunChain.Stage21KnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                  𝒜21 ε21 →
                                ∀
                                  {𝒜K :
                                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                        (KzgWire.ByteList × KzgWire.ByteList) →
                                      Prop}
                                  {εK : ℝ},
                                  RunChain.KzgBlake3CollisionResistant
                                      (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜K εK →
                                    ∀
                                      {𝒜B :
                                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                            (List UInt8 × List UInt8) →
                                          Prop}
                                      {εB : ℝ},
                                      RunChain.Blake3CollisionResistant
                                          (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜B εB →
                                        ∀
                                          {𝒜F :
                                            Ix.Cert.Crypto.Adversary
                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                (Option RunChain.FoldQuery) →
                                              Prop}
                                          {εF : ℝ},
                                          RunChain.FoldChallengeBoundBN254
                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                              (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch 𝒜F
                                              εF →
                                            ∀
                                              (rep43 rep32 :
                                                Ix.Cert.Crypto.Setting.SRS
                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                  List UInt8 ×
                                                      List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                    KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                              {𝒜 :
                                                Ix.Cert.Crypto.Adversary
                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                    (List UInt8 ×
                                                      List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                                                  Prop},
                                              RunChain.ChainClosureToRootBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B
                                                  𝒜F →
                                                ∀ (tQ43 tQ32 : ℕ),
                                                  (∀
                                                      (A :
                                                        Ix.Cert.Crypto.Adversary
                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                          (List UInt8 ×
                                                            List UInt8 ×
                                                              Ix.Cert.AiurCompression.TerminalArgument.Rep arg)),
                                                      𝒜 A →
                                                        BudQ tQ43
                                                          (Ix.Cert.Crypto.Adversary.run
                                                            (ShplonkStageKs.rootReduction Kz
                                                              (RunChain.view43BN254
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                                                anch g τOf hHonest)
                                                              (RunChain.adv43 P anch rep43 A)))) →
                                                    (∀
                                                        (A :
                                                          Ix.Cert.Crypto.Adversary
                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                            (List UInt8 ×
                                                              List UInt8 ×
                                                                Ix.Cert.AiurCompression.TerminalArgument.Rep arg)),
                                                        𝒜 A →
                                                          BudQ tQ32
                                                            (Ix.Cert.Crypto.Adversary.run
                                                              (ShplonkStageKs.rootReduction Kz
                                                                (RunChain.view32BN254
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P anch g τOf hHonest)
                                                                (RunChain.adv32 P anch rep32 A)))) →
                                                      ∀ {kA kV : CertiFri.P3.Wire.Key}
                                                        {sysV :
                                                          CertiFri.Stark.System CertiFri.P3.Goldilocks
                                                            CertiFri.P3.Digest}
                                                        {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
                                                        {idx : ℕ} {vkV : ByteArray}
                                                        (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
                                                        CertiFri.P3.Wire.decodeKey vkV = some kV →
                                                          CertiFri.Stark.Profile.keyChecksPinnedImported
                                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                CertiFri.Stark.Preset.binary vkV TV false true =
                                                              true →
                                                            CertiFri.P3.Wire.Key.toPinnedSystem kV = some sysV →
                                                              ∀
                                                                (childrenOf :
                                                                  {rootStmt :
                                                                      Aggr.AggrNodeStmt Address Address
                                                                        Ix.DynamicLink.EvalAssumption Address
                                                                        Ix.Cert.MultiStark.K
                                                                        Ix.DynamicLink.DynamicLinkStatement
                                                                        Ix.DynamicLink.LinkedCircuitEntry} →
                                                                    Ix.Cert.Aggr.AcceptedAggrTree
                                                                        (RunChain.ChainParamsBN254.sem P)
                                                                        (RunChain.ChainParamsBN254.batchClaim P)
                                                                        rootStmt →
                                                                      List Ix.Cert.Aggr.Recursion.ByteNode)
                                                                {𝒜R :
                                                                  Ix.Cert.Crypto.Adversary
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                                                    Prop}
                                                                {εR : ℝ},
                                                                RunChain.RootChildrenKnowledgeSound
                                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                      arg)
                                                                    P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                                    (PipelineConsumer.childOkVm kA kV) 𝒜R εR →
                                                                  ∀
                                                                    {𝒜L :
                                                                      Ix.Cert.Crypto.KsSpec.Adv
                                                                          (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                              arg)
                                                                            kA kV sysV TV) →
                                                                        Prop}
                                                                    {εL : ℝ},
                                                                    Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          kA kV sysV TV)
                                                                        𝒜L εL →
                                                                      (∀
                                                                          (A :
                                                                            Ix.Cert.Crypto.Adversary
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              (List UInt8 ×
                                                                                List UInt8 ×
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                                    arg)),
                                                                          𝒜 A → 𝒜R (RunChain.advRoot P A)) →
                                                                        ∀
                                                                          (A :
                                                                            Ix.Cert.Crypto.Adversary
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              (List UInt8 ×
                                                                                List UInt8 ×
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                                    arg)),
                                                                          𝒜 A →
                                                                            (∀
                                                                                (E :
                                                                                  Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P
                                                                                          Ix.Cert.Aggr.Recursion.ByteNode
                                                                                          childrenOf
                                                                                          (PipelineConsumer.childOkVm kA
                                                                                            kV)) ×
                                                                                      Ix.Cert.Crypto.KsSpec.Proof
                                                                                          (RunChain.ksRootC
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            P
                                                                                            Ix.Cert.Aggr.Recursion.ByteNode
                                                                                            childrenOf
                                                                                            (PipelineConsumer.childOkVm
                                                                                              kA kV)) ×
                                                                                        Ix.Cert.Crypto.KsSpec.Rep
                                                                                          (RunChain.ksRootC
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            P
                                                                                            Ix.Cert.Aggr.Recursion.ByteNode
                                                                                            childrenOf
                                                                                            (PipelineConsumer.childOkVm
                                                                                              kA kV)) →
                                                                                    Ix.Cert.Crypto.KsSpec.Wit
                                                                                      (RunChain.ksRootC
                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                          arg)
                                                                                        P
                                                                                        Ix.Cert.Aggr.Recursion.ByteNode
                                                                                        childrenOf
                                                                                        (PipelineConsumer.childOkVm kA
                                                                                          kV))),
                                                                                𝒜L
                                                                                  (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                    (RunChain.ksRootC
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P Ix.Cert.Aggr.Recursion.ByteNode
                                                                                      childrenOf
                                                                                      (PipelineConsumer.childOkVm kA
                                                                                        kV))
                                                                                    kA kV sysV TV
                                                                                    (fun
                                                                                        (x :
                                                                                          Ix.Cert.Crypto.KsSpec.Stmt
                                                                                            (RunChain.ksRootC
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              P
                                                                                              Ix.Cert.Aggr.Recursion.ByteNode
                                                                                              childrenOf
                                                                                              (PipelineConsumer.childOkVm
                                                                                                kA kV)))
                                                                                        (cs :
                                                                                          Ix.Cert.Crypto.KsSpec.Wit
                                                                                            (RunChain.ksRootC
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              P
                                                                                              Ix.Cert.Aggr.Recursion.ByteNode
                                                                                              childrenOf
                                                                                              (PipelineConsumer.childOkVm
                                                                                                kA kV))) =>
                                                                                      cs)
                                                                                    (RunChain.advRoot P A) E)) →
                                                                              (∀ (ω : Ω),
                                                                                  Ix.Cert.AiurCompression.TerminalArgument.repValid
                                                                                    arg ω
                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                      (RunChain.advTerminal P A) ω)) →
                                                                                (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                    ShplonkAgm.AgmRep
                                                                                      (RunChain.ChainParamsBN254.M P) g
                                                                                      (τOf ω) Q
                                                                                      (rep43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)
                                                                                        Q)) →
                                                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                      ShplonkAgm.AgmRep
                                                                                        (RunChain.ChainParamsBN254.M P)
                                                                                        g (τOf ω) Q
                                                                                        (rep32
                                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                              arg)
                                                                                            ω)
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω)
                                                                                          Q)) →
                                                                                    ∃ (E :
                                                                                      (List UInt8 × List UInt8) ×
                                                                                          List UInt8 × Unit →
                                                                                        List
                                                                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                                                                      (Ix.Cert.Crypto.prob
                                                                                          fun (ω : Ω) =>
                                                                                          Ix.Cert.AiurCompression.TerminalArgument.plonkVerify
                                                                                              arg ω
                                                                                              (Ix.Cert.AiurCompression.AiurScsTerminalKey.vkBytes
                                                                                                key)
                                                                                              (Ix.Cert.AiurCompression.terminalPublics
                                                                                                (Ix.Cert.AiurCompression.StatementPolicy.terminalDigest
                                                                                                  (RunChain.ChainParamsBN254.pol
                                                                                                    P)
                                                                                                  (Ix.Cert.AiurCompression.StageManifest.rootKeyPin
                                                                                                    (RunChain.ChainParamsBN254.manifest
                                                                                                      P))
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))))
                                                                                              (Prod.fst
                                                                                                (Prod.snd
                                                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                                                    A ω))) ∧
                                                                                            (¬(RunChain.L3RunNonRootConclusionBN254
                                                                                                    P
                                                                                                    (anch
                                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                          arg)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        A ω)) ∧
                                                                                                  RunChain.AcceptRoot P
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        (RunChain.advRoot
                                                                                                          P A)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          (RunChain.advRoot
                                                                                                            P A)
                                                                                                          ω)))) ∨
                                                                                              (¬∃ (rootStmt :
                                                                                                    Aggr.AggrNodeStmt
                                                                                                      Address Address
                                                                                                      Ix.DynamicLink.EvalAssumption
                                                                                                      Address
                                                                                                      Ix.Cert.MultiStark.K
                                                                                                      Ix.DynamicLink.DynamicLinkStatement
                                                                                                      Ix.DynamicLink.LinkedCircuitEntry)
                                                                                                    (t :
                                                                                                    Ix.Cert.Aggr.AcceptedAggrTree
                                                                                                      (RunChain.ChainParamsBN254.sem
                                                                                                        P)
                                                                                                      (RunChain.ChainParamsBN254.batchClaim
                                                                                                        P)
                                                                                                      rootStmt),
                                                                                                    RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                        P
                                                                                                        (Prod.fst
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P A)
                                                                                                              ω)))
                                                                                                        rootStmt ∧
                                                                                                      E
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P A)
                                                                                                              ω) =
                                                                                                          childrenOf t ∧
                                                                                                        ∀
                                                                                                          c ∈
                                                                                                            E
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (RunChain.advRoot
                                                                                                                  P A)
                                                                                                                ω),
                                                                                                          PipelineConsumer.childOkVm
                                                                                                            kA kV c) ∨
                                                                                                Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                  kA kV idx
                                                                                                  (E
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      (RunChain.advRoot
                                                                                                        P A)
                                                                                                      ω)))) ≤
                                                                                        (↑tQ43 + ↑tQ32) / 2 ^ 100 +
                                                                                            (εT + εI43 + εI32 + ε21 +
                                                                                                εR +
                                                                                              εL) +
                                                                                          (εK + εB + εF)
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits

/--
info: @PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} {key : RunChain.Bls.AiurScsTerminalKeyBls sha256}
  {arg : RunChain.Bls.TerminalArgumentBls Ω} (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr),
  Ix.Cert.AiurCompression.ManifestPinned sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      RunChain.Bls.CompilerBridgesBLS12381 key arg P anch →
        ∀
          {𝒜T :
            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
              Prop}
          {εT : ℝ},
          RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T εT →
            ∀
              {𝒜43 :
                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (RunChain.Bls.Stmt43 ×
                      List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)) →
                  Prop}
              {ε43 : ℝ},
              RunChain.Bls.Stage43KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf 𝒜43
                  ε43 →
                ∀
                  {𝒜32 :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (RunChain.Bls.Stmt32 ×
                          List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)) →
                      Prop}
                  {ε32 : ℝ},
                  RunChain.Bls.Stage32KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                      𝒜32 ε32 →
                    ∀
                      {𝒜21 :
                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                          Prop}
                      {ε21 : ℝ},
                      RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21 ε21 →
                        ∀
                          {𝒜K :
                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                (KzgWire.ByteList × KzgWire.ByteList) →
                              Prop}
                          {εK : ℝ},
                          RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                            ∀
                              {𝒜B :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                    (List UInt8 × List UInt8) →
                                  Prop}
                              {εB : ℝ},
                              RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B εB →
                                ∀
                                  {𝒜F :
                                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                        (Option RunChain.FoldQuery) →
                                      Prop}
                                  {εF : ℝ},
                                  RunChain.Bls.FoldChallengeBoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                                      (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P)
                                      anch 𝒜F εF →
                                    ∀
                                      (rep43 rep32 :
                                        Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                          List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                            KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
                                      {𝒜 :
                                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                            (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                          Prop},
                                      RunChain.Bls.ChainClosureToRootBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B
                                          𝒜F →
                                        ∀ {kA kV : CertiFri.P3.Wire.Key}
                                          {sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
                                          {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ}
                                          {vkV : ByteArray} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
                                          CertiFri.P3.Wire.decodeKey vkV = some kV →
                                            CertiFri.Stark.Profile.keyChecksPinnedImported
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                  CertiFri.Stark.Preset.binary vkV TV false true =
                                                true →
                                              CertiFri.P3.Wire.Key.toPinnedSystem kV = some sysV →
                                                ∀
                                                  (childrenOf :
                                                    {rootStmt :
                                                        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
                                                          Address Ix.Cert.MultiStark.K
                                                          Ix.DynamicLink.DynamicLinkStatement
                                                          Ix.DynamicLink.LinkedCircuitEntry} →
                                                      Ix.Cert.Aggr.AcceptedAggrTree
                                                          (RunChain.Bls.ChainParamsBLS12381.sem P)
                                                          (RunChain.Bls.ChainParamsBLS12381.batchClaim P) rootStmt →
                                                        List Ix.Cert.Aggr.Recursion.ByteNode)
                                                  {𝒜R :
                                                    Ix.Cert.Crypto.Adversary
                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                        ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                                      Prop}
                                                  {εR : ℝ},
                                                  RunChain.Bls.RootChildrenKnowledgeSound
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                      Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                      (PipelineConsumer.childOkVm kA kV) 𝒜R εR →
                                                    ∀
                                                      {𝒜L :
                                                        Ix.Cert.Crypto.KsSpec.Adv
                                                            (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV sysV
                                                              TV) →
                                                          Prop}
                                                      {εL : ℝ},
                                                      Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                          (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV sysV
                                                            TV)
                                                          𝒜L εL →
                                                        (∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                            𝒜 A → 𝒜R (RunChain.Bls.advRoot P A)) →
                                                          ∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                            𝒜 A →
                                                              (∀
                                                                  (E :
                                                                    Ix.Cert.Crypto.KsSpec.Stmt
                                                                          (RunChain.Bls.ksRootC
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                                            (PipelineConsumer.childOkVm kA kV)) ×
                                                                        Ix.Cert.Crypto.KsSpec.Proof
                                                                            (RunChain.Bls.ksRootC
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P Ix.Cert.Aggr.Recursion.ByteNode
                                                                              childrenOf
                                                                              (PipelineConsumer.childOkVm kA kV)) ×
                                                                          Ix.Cert.Crypto.KsSpec.Rep
                                                                            (RunChain.Bls.ksRootC
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P Ix.Cert.Aggr.Recursion.ByteNode
                                                                              childrenOf
                                                                              (PipelineConsumer.childOkVm kA kV)) →
                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                        (RunChain.Bls.ksRootC
                                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                          P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                                          (PipelineConsumer.childOkVm kA kV))),
                                                                  𝒜L
                                                                    (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                      (RunChain.Bls.ksRootC
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                                                                        (PipelineConsumer.childOkVm kA kV))
                                                                      kA kV sysV TV
                                                                      (fun
                                                                          (x :
                                                                            Ix.Cert.Crypto.KsSpec.Stmt
                                                                              (RunChain.Bls.ksRootC
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P Ix.Cert.Aggr.Recursion.ByteNode
                                                                                childrenOf
                                                                                (PipelineConsumer.childOkVm kA kV)))
                                                                          (cs :
                                                                            Ix.Cert.Crypto.KsSpec.Wit
                                                                              (RunChain.Bls.ksRootC
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P Ix.Cert.Aggr.Recursion.ByteNode
                                                                                childrenOf
                                                                                (PipelineConsumer.childOkVm kA kV))) =>
                                                                        cs)
                                                                      (RunChain.Bls.advRoot P A) E)) →
                                                                (∀ (ω : Ω),
                                                                    RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                        (RunChain.Bls.advTerminal P A) ω)) →
                                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                      RunChain.Bls.AgmRepBls
                                                                        (RunChain.Bls.ChainParamsBLS12381.M P) g (τOf ω)
                                                                        Q
                                                                        (rep43
                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            ω)
                                                                          (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                    (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                        RunChain.Bls.AgmRepBls
                                                                          (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                          (τOf ω) Q
                                                                          (rep32
                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              ω)
                                                                            (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                      ∃ (E :
                                                                        (List UInt8 × List UInt8) × List UInt8 × Unit →
                                                                          List Ix.Cert.Aggr.Recursion.ByteNode),
                                                                        (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                            RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                arg ω
                                                                                (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                  key)
                                                                                (RunChain.Bls.terminalPublicsBls
                                                                                  (Ix.Cert.AiurCompression.StatementPolicy.terminalDigest
                                                                                    (RunChain.Bls.ChainParamsBLS12381.pol
                                                                                      P)
                                                                                    (Ix.Cert.AiurCompression.StageManifest.rootKeyPin
                                                                                      (RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                        P))
                                                                                    (Prod.fst
                                                                                      (Ix.Cert.Crypto.Adversary.output A
                                                                                        ω))))
                                                                                (Prod.fst
                                                                                  (Prod.snd
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))) ∧
                                                                              (¬(RunChain.Bls.L3RunNonRootConclusionBLS12381
                                                                                      P
                                                                                      (anch
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          ω))
                                                                                      (Prod.fst
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)) ∧
                                                                                    RunChain.Bls.AcceptRoot P
                                                                                      (Prod.fst
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          (RunChain.Bls.advRoot P A) ω))
                                                                                      (Prod.fst
                                                                                        (Prod.snd
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            (RunChain.Bls.advRoot P A)
                                                                                            ω)))) ∨
                                                                                (¬∃ (rootStmt :
                                                                                      Aggr.AggrNodeStmt Address Address
                                                                                        Ix.DynamicLink.EvalAssumption
                                                                                        Address Ix.Cert.MultiStark.K
                                                                                        Ix.DynamicLink.DynamicLinkStatement
                                                                                        Ix.DynamicLink.LinkedCircuitEntry)
                                                                                      (t :
                                                                                      Ix.Cert.Aggr.AcceptedAggrTree
                                                                                        (RunChain.Bls.ChainParamsBLS12381.sem
                                                                                          P)
                                                                                        (RunChain.Bls.ChainParamsBLS12381.batchClaim
                                                                                          P)
                                                                                        rootStmt),
                                                                                      RunChain.Bls.ChainParamsBLS12381.claimsBindStmt
                                                                                          P
                                                                                          (Prod.fst
                                                                                            (Prod.fst
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                (RunChain.Bls.advRoot P
                                                                                                  A)
                                                                                                ω)))
                                                                                          rootStmt ∧
                                                                                        E
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                (RunChain.Bls.advRoot P
                                                                                                  A)
                                                                                                ω) =
                                                                                            childrenOf t ∧
                                                                                          ∀
                                                                                            c ∈
                                                                                              E
                                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                                  (RunChain.Bls.advRoot
                                                                                                    P A)
                                                                                                  ω),
                                                                                            PipelineConsumer.childOkVm
                                                                                              kA kV c) ∨
                                                                                  Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                    kA kV idx
                                                                                    (E
                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                        (RunChain.Bls.advRoot P A)
                                                                                        ω)))) ≤
                                                                          εT + (ε43 + ε32 + ε21 + εR + εL) +
                                                                            (εK + εB + εF)
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381

/--
info: PipelineConsumer.childOkVm : CertiFri.P3.Wire.Key → CertiFri.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → Prop
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.childOkVm

/--
info: def IxCCAiur.Compression.PipelineConsumer.childOkVm : CertiFri.P3.Wire.Key →
  CertiFri.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (kA kV : CertiFri.P3.Wire.Key) (c : Ix.Cert.Aggr.Recursion.ByteNode) =>
  Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c
-/
#guard_msgs (whitespace := lax) in
#print IxCCAiur.Compression.PipelineConsumer.childOkVm

/--
info: @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω] {kA kV : CertiFri.P3.Wire.Key}
  {sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  CertiFri.P3.Wire.Key.toPinnedSystem kV = some sysV →
    CertiFri.P3.Wire.Key.preprocessedCommit kV = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        CertiFri.Stark.System.FixedOk sysV →
          ∀ (Kr : Ix.Cert.Crypto.KsSpec Ω)
            (childrenOf :
              Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode),
            (∀ (ω : Ω) (x : Ix.Cert.Crypto.KsSpec.Stmt Kr) (w : Ix.Cert.Crypto.KsSpec.Wit Kr),
                Ix.Cert.Crypto.KsSpec.rel Kr ω x w →
                  ∀ c ∈ childrenOf x w,
                    Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c) →
              ∀ {𝒜r : Ix.Cert.Crypto.KsSpec.Adv Kr → Prop} {εr : ℝ},
                Ix.Cert.Crypto.KnowledgeSoundAgainst Kr 𝒜r εr →
                  ∀
                    {𝒜l :
                      Ix.Cert.Crypto.KsSpec.Adv
                          (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV) →
                        Prop}
                    {εl : ℝ},
                    Ix.Cert.Crypto.KnowledgeSoundAgainst
                        (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV) 𝒜l εl →
                      ∀ (A : Ix.Cert.Crypto.KsSpec.Adv Kr),
                        𝒜r A →
                          Ix.Cert.Crypto.KsSpec.Algebraic Kr A →
                            (∀
                                (E :
                                  Ix.Cert.Crypto.KsSpec.Stmt Kr ×
                                      Ix.Cert.Crypto.KsSpec.Proof Kr × Ix.Cert.Crypto.KsSpec.Rep Kr →
                                    Ix.Cert.Crypto.KsSpec.Wit Kr),
                                𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV childrenOf A E)) →
                              ∀ {T C : Ω → Prop} {ε : ℝ},
                                (Ix.Cert.Crypto.prob fun (ω : Ω) => T ω ∧ ¬C ω) ≤ ε →
                                  (∀ (ω : Ω),
                                      C ω →
                                        Ix.Cert.Crypto.KsSpec.verify Kr ω
                                          (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
                                    ∃ (E :
                                      Ix.Cert.Crypto.KsSpec.Stmt Kr ×
                                          Ix.Cert.Crypto.KsSpec.Proof Kr × Ix.Cert.Crypto.KsSpec.Rep Kr →
                                        Ix.Cert.Crypto.KsSpec.Wit Kr),
                                      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                          T ω ∧
                                            (¬C ω ∨
                                              ¬Ix.Cert.Crypto.KsSpec.rel Kr ω
                                                    (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                                    (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                                Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                                  (childrenOf (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                                    (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                                        ε + (εr + εl)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound

/--
info: @PipelineConsumer.not_pipeline_new_assumptions_all : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254) (kA kV : CertiFri.P3.Wire.Key)
  (sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
  (TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks)
  (childrenOf :
    {rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry} →
      Ix.Cert.Aggr.AcceptedAggrTree (RunChain.ChainParamsBN254.sem P) (RunChain.ChainParamsBN254.batchClaim P)
          rootStmt →
        List Ix.Cert.Aggr.Recursion.ByteNode)
  [Nonempty Ω] {ε : ℝ},
  ε < 1 →
    ((∃ (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
          (∀ c ∈ cs, PipelineConsumer.childOkVm kA kV c) ∧
            ∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c) →
        ¬Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV)
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV)) => True) ε) ∧
      ∀
        (A :
          Ix.Cert.Crypto.KsSpec.Adv
            (RunChain.ksRootC S P Ix.Cert.Aggr.Recursion.ByteNode childrenOf (PipelineConsumer.childOkVm kA kV))),
        (∀ (ω : Ω),
            RunChain.AcceptRoot P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
              (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
          (∀ (ω : Ω)
              (rootStmt :
                Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
                  Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
              (t :
                Ix.Cert.Aggr.AcceptedAggrTree (RunChain.ChainParamsBN254.sem P) (RunChain.ChainParamsBN254.batchClaim P)
                  rootStmt),
              RunChain.ChainParamsBN254.claimsBindStmt P (Prod.fst (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)))
                  rootStmt →
                ∃ c ∈ childrenOf t, ¬PipelineConsumer.childOkVm kA kV c) →
            ¬RunChain.RootChildrenKnowledgeSound S P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                (PipelineConsumer.childOkVm kA kV)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.ksRootC S P Ix.Cert.Aggr.Recursion.ByteNode childrenOf
                          (PipelineConsumer.childOkVm kA kV))) =>
                  True)
                ε
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all

/--
info: @PipelineConsumer.pipeline_event_not_trivial : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (T NR AR Rel Cons : Ω → Prop),
  (∀ (ω : Ω), T ω) →
    (∀ (ω : Ω), ¬NR ω) →
      ∀ {ε : ℝ}, ε < 1 → ¬(Ix.Cert.Crypto.prob fun (ω : Ω) => T ω ∧ (¬(NR ω ∧ AR ω) ∨ ¬Rel ω ∨ Cons ω)) ≤ ε
-/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial

end IxCCAiur.Compression.PipelineAudit
