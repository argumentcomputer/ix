import IxCCAiur.Compression.PipelineConsumer

/-! # Audit of the pipeline statements down to the IxVM consumer statements

Axiom pins and full-statement locks for the final statements of the pairing-wrapped pipeline
(`PipelineConsumer.ixvm_pipeline_consumer_sound_bn254`, `_bits`,
`ixvm_pipeline_consumer_sound_bls12381`), the composition theorems they instantiate
(`Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound`, `leaf_consumer_sound`) and the controls
on their hypotheses. The locks print every binder type, hypothesis and conclusion in full
(`pp.deepTerms`, `pp.proofs`), so no `⋯` stands for part of a statement.

For both curves the `q`-DLOG terms of these statements come from a reduction that is a
definition (`ShplonkStageKs.rootReduction`) with proved correctness
(`ShplonkStageKs.rootReduction_correct`, no hypothesis about running time); `q`-DLOG hardness
(`QDlogHard`) is assumed; and the budget statements `hRed43`, `hRed32` are the only assumptions
about running time, which Lean cannot express.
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

/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one

/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest

/-- info: 'IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all

/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory

/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial

/-- info: 'Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound

/-- info: 'Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound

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
      RunChain.ClaimsBindingPinned (RunChain.ChainParamsBN254.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → Ix.Cert.Compression.Foreign.BN254Fr) → RunChain.Data4),
          RunChain.CompilerBridgesBN254 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                    (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω))
                    (τOf ω))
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
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.AiurCompression.terminalKsSpec key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (Ix.Cert.AiurCompression.terminalKsSpec key arg)} {εT : ℝ},
                      TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            RunChain.StageClass
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                                hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                RunChain.StageClass
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)}
                              {εI32 : ℝ},
                              ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)
                                  (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    RunChain.StageClass
                                      (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ε21 : ℝ},
                                  RunChain.Stage21KnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                      P 𝒜21 ℰ21 ε21 →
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
                                            Ix.Cert.Crypto.Adversary
                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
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
                                                  (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch
                                                  𝒜F εF →
                                                ∀
                                                  (rep43 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        RunChain.Data4 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  (rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        RunChain.Data3 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                        (List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                                                      Prop},
                                                  RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43
                                                      𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                    ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 ×
                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (Ix.Cert.AiurCompression.terminalKsSpec key arg)),
                                                          𝒜 A' →
                                                            ℰT (RunChain.advTerminal P A') ET →
                                                              BudQ (RunChain.budget43 tA tET rc43 D)
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (ShplonkStageKs.rootReduction Kz
                                                                    (RunChain.view43BN254
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      P anch g τOf hHonest)
                                                                    (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.ks43BN254
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P anch g τOf)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.advTerminal P A') ET →
                                                                ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                  BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                    (Ix.Cert.Crypto.Adversary.run
                                                                      (ShplonkStageKs.rootReduction Kz
                                                                        (RunChain.view32BN254
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          P anch g τOf hHonest)
                                                                        (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                          E43)))) →
                                                          ∀ (dV dA : StarkWire.Digest32Words)
                                                            {𝒜R :
                                                              RunChain.StageClass
                                                                (RunChain.ksRootC
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA)}
                                                            {ℰR :
                                                              Ix.Cert.Crypto.KsSpec.ExtClass
                                                                (RunChain.ksRootC
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA)}
                                                            {εR : ℝ},
                                                            RunChain.RootChildrenKnowledgeSound
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                                                dV dA 𝒜R ℰR εR →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                            arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks43BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks32BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks21
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P)),
                                                                  𝒜 A' →
                                                                    ℰT (RunChain.advTerminal P A') ET →
                                                                      ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                        ℰ32
                                                                            (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                              E43)
                                                                            E32 →
                                                                          ℰ21
                                                                              (RunChain.adv21 P dec4 rep43 rep32 A' ET
                                                                                E43 E32)
                                                                              E21 →
                                                                            𝒜R
                                                                              (RunChain.advRoot P dec4 rep43 rep32 A' ET
                                                                                E43 E32 E21)) →
                                                                ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
                                                                  {sysV :
                                                                    Cryptix.CertiFRI.Stark.System
                                                                      Cryptix.CertiFRI.P3.Goldilocks
                                                                      Cryptix.CertiFRI.P3.Digest}
                                                                  {TV :
                                                                    Cryptix.CertiFRI.Exec.Stark.FixedTrace
                                                                      Cryptix.CertiFRI.P3.Goldilocks}
                                                                  {idx : ℕ}
                                                                  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
                                                                  {𝒜L :
                                                                    Ix.Cert.Crypto.KsSpec.Adv
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          kA kV sysV TV idx
                                                                          (RunChain.ChildAcceptedInCircuit dV dA)) →
                                                                      Prop}
                                                                  {εL : ℝ},
                                                                  Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                      (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        kA kV sysV TV idx
                                                                        (RunChain.ChildAcceptedInCircuit dV dA))
                                                                      𝒜L εL →
                                                                    (∀
                                                                        (B :
                                                                          Ix.Cert.Crypto.KsSpec.Adv
                                                                            (RunChain.ksRootC
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA))
                                                                        (E :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.ksRootC
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA)),
                                                                        𝒜R B →
                                                                          ℰR B E →
                                                                            𝒜L
                                                                              (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                (RunChain.ksRootC
                                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                    arg)
                                                                                  P dV dA)
                                                                                kA kV sysV TV idx
                                                                                (RunChain.ChildAcceptedInCircuit dV dA)
                                                                                (fun
                                                                                    (x :
                                                                                      Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA))
                                                                                    (cs :
                                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA)) =>
                                                                                  cs)
                                                                                B E)) →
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
                                                                          (∀ (ω : Ω),
                                                                              Ix.Cert.AiurCompression.TerminalArgument.repValid
                                                                                arg ω
                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                  (RunChain.advTerminal P A) ω)) →
                                                                            (∀
                                                                                (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg)),
                                                                                ℰT (RunChain.advTerminal P A) ET →
                                                                                  ∀ (ω : Ω) (Q : KzgWire.G1Point),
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
                                                                                        (RunChain.d4Of P dec4 ET
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))
                                                                                        Q)) →
                                                                              (∀
                                                                                  (ET :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                        key arg))
                                                                                  (E43 :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (RunChain.ks43BN254
                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                          arg)
                                                                                        P anch g τOf)),
                                                                                  ℰT (RunChain.advTerminal P A) ET →
                                                                                    ℰ43
                                                                                        (RunChain.adv43 P dec4 rep43 A
                                                                                          ET)
                                                                                        E43 →
                                                                                      ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                        ShplonkAgm.AgmRep
                                                                                          (RunChain.ChainParamsBN254.M
                                                                                            P)
                                                                                          g (τOf ω) Q
                                                                                          (rep32
                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              ω)
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              A ω)
                                                                                            (RunChain.d3Of P dec4 rep43
                                                                                              ET E43
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                  arg)
                                                                                                ω)
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))
                                                                                            Q)) →
                                                                                ∃ (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg))
                                                                                  (E43 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks43BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E32 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks32BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E21 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks21
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P))
                                                                                  (ER :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ksRootC
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P dV dA)),
                                                                                  ℰT (RunChain.advTerminal P A) ET ∧
                                                                                    ℰ43
                                                                                        (RunChain.adv43 P dec4 rep43 A
                                                                                          ET)
                                                                                        E43 ∧
                                                                                      ℰ32
                                                                                          (RunChain.adv32 P dec4 rep43
                                                                                            rep32 A ET E43)
                                                                                          E32 ∧
                                                                                        ℰ21
                                                                                            (RunChain.adv21 P dec4 rep43
                                                                                              rep32 A ET E43 E32)
                                                                                            E21 ∧
                                                                                          ℰR
                                                                                              (RunChain.advRoot P dec4
                                                                                                rep43 rep32 A ET E43 E32
                                                                                                E21)
                                                                                              ER ∧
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
                                                                                                        RunChain.AcceptRoot
                                                                                                          P
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Prod.snd
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (RunChain.advRoot
                                                                                                                  P dec4
                                                                                                                  rep43
                                                                                                                  rep32
                                                                                                                  A ET
                                                                                                                  E43
                                                                                                                  E32
                                                                                                                  E21)
                                                                                                                ω)))) ∨
                                                                                                    ¬RunChain.RootChildrenOf
                                                                                                          (RunChain.ChainParamsBN254.sem
                                                                                                            P)
                                                                                                          (RunChain.ChainParamsBN254.batchClaim
                                                                                                            P)
                                                                                                          (RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                            P)
                                                                                                          dV dA
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω))
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω)) ∨
                                                                                                      Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                        kA kV idx
                                                                                                        (ER
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            (RunChain.advRoot
                                                                                                              P dec4
                                                                                                              rep43
                                                                                                              rep32 A ET
                                                                                                              E43 E32
                                                                                                              E21)
                                                                                                            ω)))) ≤
                                                                                              εQ
                                                                                                      (RunChain.budget43
                                                                                                        tA tET rc43 D) +
                                                                                                    εQ
                                                                                                      (RunChain.budget32
                                                                                                        tA tET tE43 rc32
                                                                                                        D) +
                                                                                                  (εT + εI43 + εI32 +
                                                                                                        ε21 +
                                                                                                      εR +
                                                                                                    εL) +
                                                                                                (εK + εB + εF)
-/
#guard_msgs in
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
      RunChain.ClaimsBindingPinned (RunChain.ChainParamsBN254.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → Ix.Cert.Compression.Foreign.BN254Fr) → RunChain.Data4),
          RunChain.CompilerBridgesBN254 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                    (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω))
                    (τOf ω))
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
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.AiurCompression.terminalKsSpec key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (Ix.Cert.AiurCompression.terminalKsSpec key arg)} {εT : ℝ},
                      TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            RunChain.StageClass
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf
                                hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                RunChain.StageClass
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)}
                              {εI32 : ℝ},
                              ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf)
                                  (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                    τOf hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    RunChain.StageClass
                                      (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ε21 : ℝ},
                                  RunChain.Stage21KnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                      P 𝒜21 ℰ21 ε21 →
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
                                            Ix.Cert.Crypto.Adversary
                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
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
                                                  (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch
                                                  𝒜F εF →
                                                ∀
                                                  (rep43 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        RunChain.Data4 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  (rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        RunChain.Data3 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                        (List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                                                      Prop},
                                                  RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43
                                                      𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                    ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 ×
                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (Ix.Cert.AiurCompression.terminalKsSpec key arg)),
                                                          𝒜 A' →
                                                            ℰT (RunChain.advTerminal P A') ET →
                                                              BudQ (RunChain.budget43 tA tET rc43 D)
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (ShplonkStageKs.rootReduction Kz
                                                                    (RunChain.view43BN254
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      P anch g τOf hHonest)
                                                                    (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.ks43BN254
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P anch g τOf)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.advTerminal P A') ET →
                                                                ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                  BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                    (Ix.Cert.Crypto.Adversary.run
                                                                      (ShplonkStageKs.rootReduction Kz
                                                                        (RunChain.view32BN254
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          P anch g τOf hHonest)
                                                                        (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                          E43)))) →
                                                          ∀ (dV dA : StarkWire.Digest32Words)
                                                            {𝒜R :
                                                              RunChain.StageClass
                                                                (RunChain.ksRootC
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA)}
                                                            {ℰR :
                                                              Ix.Cert.Crypto.KsSpec.ExtClass
                                                                (RunChain.ksRootC
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA)}
                                                            {εR : ℝ},
                                                            RunChain.RootChildrenKnowledgeSound
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                                                dV dA 𝒜R ℰR εR →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                            arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks43BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks32BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks21
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P)),
                                                                  𝒜 A' →
                                                                    ℰT (RunChain.advTerminal P A') ET →
                                                                      ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                        ℰ32
                                                                            (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                              E43)
                                                                            E32 →
                                                                          ℰ21
                                                                              (RunChain.adv21 P dec4 rep43 rep32 A' ET
                                                                                E43 E32)
                                                                              E21 →
                                                                            𝒜R
                                                                              (RunChain.advRoot P dec4 rep43 rep32 A' ET
                                                                                E43 E32 E21)) →
                                                                ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
                                                                  {sysV :
                                                                    Cryptix.CertiFRI.Stark.System
                                                                      Cryptix.CertiFRI.P3.Goldilocks
                                                                      Cryptix.CertiFRI.P3.Digest}
                                                                  {TV :
                                                                    Cryptix.CertiFRI.Exec.Stark.FixedTrace
                                                                      Cryptix.CertiFRI.P3.Goldilocks}
                                                                  {idx : ℕ}
                                                                  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
                                                                  {𝒜L :
                                                                    Ix.Cert.Crypto.KsSpec.Adv
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          kA kV sysV TV idx
                                                                          (RunChain.ChildAcceptedInCircuit dV dA)) →
                                                                      Prop}
                                                                  {εL : ℝ},
                                                                  Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                      (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        kA kV sysV TV idx
                                                                        (RunChain.ChildAcceptedInCircuit dV dA))
                                                                      𝒜L εL →
                                                                    (∀
                                                                        (B :
                                                                          Ix.Cert.Crypto.KsSpec.Adv
                                                                            (RunChain.ksRootC
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA))
                                                                        (E :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.ksRootC
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA)),
                                                                        𝒜R B →
                                                                          ℰR B E →
                                                                            𝒜L
                                                                              (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                (RunChain.ksRootC
                                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                    arg)
                                                                                  P dV dA)
                                                                                kA kV sysV TV idx
                                                                                (RunChain.ChildAcceptedInCircuit dV dA)
                                                                                (fun
                                                                                    (x :
                                                                                      Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA))
                                                                                    (cs :
                                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                                        (RunChain.ksRootC
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA)) =>
                                                                                  cs)
                                                                                B E)) →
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
                                                                          (∀ (ω : Ω),
                                                                              Ix.Cert.AiurCompression.TerminalArgument.repValid
                                                                                arg ω
                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                  (RunChain.advTerminal P A) ω)) →
                                                                            (∀
                                                                                (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg)),
                                                                                ℰT (RunChain.advTerminal P A) ET →
                                                                                  ∀ (ω : Ω) (Q : KzgWire.G1Point),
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
                                                                                        (RunChain.d4Of P dec4 ET
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))
                                                                                        Q)) →
                                                                              (∀
                                                                                  (ET :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                        key arg))
                                                                                  (E43 :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (RunChain.ks43BN254
                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                          arg)
                                                                                        P anch g τOf)),
                                                                                  ℰT (RunChain.advTerminal P A) ET →
                                                                                    ℰ43
                                                                                        (RunChain.adv43 P dec4 rep43 A
                                                                                          ET)
                                                                                        E43 →
                                                                                      ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                        ShplonkAgm.AgmRep
                                                                                          (RunChain.ChainParamsBN254.M
                                                                                            P)
                                                                                          g (τOf ω) Q
                                                                                          (rep32
                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              ω)
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              A ω)
                                                                                            (RunChain.d3Of P dec4 rep43
                                                                                              ET E43
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                  arg)
                                                                                                ω)
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))
                                                                                            Q)) →
                                                                                ∃ (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg))
                                                                                  (E43 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks43BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E32 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks32BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E21 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ks21
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P))
                                                                                  (ER :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.ksRootC
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P dV dA)),
                                                                                  ℰT (RunChain.advTerminal P A) ET ∧
                                                                                    ℰ43
                                                                                        (RunChain.adv43 P dec4 rep43 A
                                                                                          ET)
                                                                                        E43 ∧
                                                                                      ℰ32
                                                                                          (RunChain.adv32 P dec4 rep43
                                                                                            rep32 A ET E43)
                                                                                          E32 ∧
                                                                                        ℰ21
                                                                                            (RunChain.adv21 P dec4 rep43
                                                                                              rep32 A ET E43 E32)
                                                                                            E21 ∧
                                                                                          ℰR
                                                                                              (RunChain.advRoot P dec4
                                                                                                rep43 rep32 A ET E43 E32
                                                                                                E21)
                                                                                              ER ∧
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
                                                                                                        RunChain.AcceptRoot
                                                                                                          P
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Prod.snd
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (RunChain.advRoot
                                                                                                                  P dec4
                                                                                                                  rep43
                                                                                                                  rep32
                                                                                                                  A ET
                                                                                                                  E43
                                                                                                                  E32
                                                                                                                  E21)
                                                                                                                ω)))) ∨
                                                                                                    ¬RunChain.RootChildrenOf
                                                                                                          (RunChain.ChainParamsBN254.sem
                                                                                                            P)
                                                                                                          (RunChain.ChainParamsBN254.batchClaim
                                                                                                            P)
                                                                                                          (RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                            P)
                                                                                                          dV dA
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω))
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω)) ∨
                                                                                                      Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                        kA kV idx
                                                                                                        (ER
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            (RunChain.advRoot
                                                                                                              P dec4
                                                                                                              rep43
                                                                                                              rep32 A ET
                                                                                                              E43 E32
                                                                                                              E21)
                                                                                                            ω)))) ≤
                                                                                              (↑(RunChain.budget43 tA
                                                                                                          tET rc43 D) +
                                                                                                      ↑(RunChain.budget32
                                                                                                          tA tET tE43
                                                                                                          rc32 D)) /
                                                                                                    2 ^ 100 +
                                                                                                  (εT + εI43 + εI32 +
                                                                                                        ε21 +
                                                                                                      εR +
                                                                                                    εL) +
                                                                                                (εK + εB + εF)
-/
#guard_msgs in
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
  Ix.Cert.AiurCompression.ManifestPinnedFor Ix.Cert.AiurCompression.OuterPairingCurve.bls12381 sha256
      (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      RunChain.ClaimsBindingPinned (RunChain.Bls.ChainParamsBLS12381.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → RunChain.Bls.Data4),
          RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
                    (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
              {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
              (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D),
              (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
                ∀
                  {BudQ :
                    ℕ →
                      (Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                            (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg))
                            Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
                        Prop}
                  {εQ : ℕ → ℝ},
                  Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)} {εT : ℝ},
                      RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            RunChain.Bls.StageClass
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                              (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                RunChain.Bls.StageClass
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)}
                              {εI32 : ℝ},
                              ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)
                                  (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    RunChain.Bls.StageClass
                                      (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ε21 : ℝ},
                                  RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                      𝒜21 ℰ21 ε21 →
                                    ∀
                                      {𝒜K :
                                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                            (KzgWire.ByteList × KzgWire.ByteList) →
                                          Prop}
                                      {εK : ℝ},
                                      RunChain.KzgBlake3CollisionResistant
                                          (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                                        ∀
                                          {𝒜B :
                                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (List UInt8 × List UInt8) →
                                              Prop}
                                          {εB : ℝ},
                                          RunChain.Blake3CollisionResistant
                                              (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B εB →
                                            ∀
                                              {𝒜F :
                                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                    (Option RunChain.FoldQuery) →
                                                  Prop}
                                              {εF : ℝ},
                                              RunChain.Bls.FoldChallengeBoundBLS12381
                                                  (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (RunChain.Bls.ChainParamsBLS12381.bp P)
                                                  (RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F εF →
                                                ∀
                                                  (rep43 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                        RunChain.Bls.Data4 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
                                                  (rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                        RunChain.Bls.Data3 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary
                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                        (List UInt8 ×
                                                          List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                                      Prop},
                                                  RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43
                                                      ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                    ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (RunChain.Bls.terminalKsSpecBls key arg)),
                                                          𝒜 A' →
                                                            ℰT (RunChain.Bls.advTerminal P A') ET →
                                                              BudQ (RunChain.budget43 tA tET rc43 D)
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (ShplonkStageKs.rootReduction Kz
                                                                    (RunChain.Bls.view43BLS12381
                                                                      (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                      anch g τOf hHonest)
                                                                    (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.terminalKsSpecBls key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.ks43BLS12381
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P anch
                                                                  g τOf)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                  BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                    (Ix.Cert.Crypto.Adversary.run
                                                                      (ShplonkStageKs.rootReduction Kz
                                                                        (RunChain.Bls.view32BLS12381
                                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                          P anch g τOf hHonest)
                                                                        (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET
                                                                          E43)))) →
                                                          ∀ (dV dA : StarkWire.Digest32Words)
                                                            {𝒜R :
                                                              RunChain.Bls.StageClass
                                                                (RunChain.Bls.ksRootC
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                                  dA)}
                                                            {ℰR :
                                                              Ix.Cert.Crypto.KsSpec.ExtClass
                                                                (RunChain.Bls.ksRootC
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                                  dA)}
                                                            {εR : ℝ},
                                                            RunChain.Bls.RootChildrenKnowledgeSound
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA
                                                                𝒜R ℰR εR →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.terminalKsSpecBls key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks43BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf))
                                                                  (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks32BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf))
                                                                  (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks21
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                        P)),
                                                                  𝒜 A' →
                                                                    ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                      ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                        ℰ32
                                                                            (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET
                                                                              E43)
                                                                            E32 →
                                                                          ℰ21
                                                                              (RunChain.Bls.adv21 P dec4 rep43 rep32 A'
                                                                                ET E43 E32)
                                                                              E21 →
                                                                            𝒜R
                                                                              (RunChain.Bls.advRoot P dec4 rep43 rep32
                                                                                A' ET E43 E32 E21)) →
                                                                ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
                                                                  {sysV :
                                                                    Cryptix.CertiFRI.Stark.System
                                                                      Cryptix.CertiFRI.P3.Goldilocks
                                                                      Cryptix.CertiFRI.P3.Digest}
                                                                  {TV :
                                                                    Cryptix.CertiFRI.Exec.Stark.FixedTrace
                                                                      Cryptix.CertiFRI.P3.Goldilocks}
                                                                  {idx : ℕ}
                                                                  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
                                                                  {𝒜L :
                                                                    Ix.Cert.Crypto.KsSpec.Adv
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                          kA kV sysV TV idx
                                                                          (RunChain.ChildAcceptedInCircuit dV dA)) →
                                                                      Prop}
                                                                  {εL : ℝ},
                                                                  Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                      (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                        kA kV sysV TV idx
                                                                        (RunChain.ChildAcceptedInCircuit dV dA))
                                                                      𝒜L εL →
                                                                    (∀
                                                                        (B :
                                                                          Ix.Cert.Crypto.KsSpec.Adv
                                                                            (RunChain.Bls.ksRootC
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P dV dA))
                                                                        (E :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.Bls.ksRootC
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P dV dA)),
                                                                        𝒜R B →
                                                                          ℰR B E →
                                                                            𝒜L
                                                                              (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                (RunChain.Bls.ksRootC
                                                                                  (RunChain.Bls.TerminalArgumentBls.setting
                                                                                    arg)
                                                                                  P dV dA)
                                                                                kA kV sysV TV idx
                                                                                (RunChain.ChildAcceptedInCircuit dV dA)
                                                                                (fun
                                                                                    (x :
                                                                                      Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (RunChain.Bls.ksRootC
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          P dV dA))
                                                                                    (cs :
                                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                                        (RunChain.Bls.ksRootC
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          P dV dA)) =>
                                                                                  cs)
                                                                                B E)) →
                                                                      ∀
                                                                        (A :
                                                                          Ix.Cert.Crypto.Adversary
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            (List UInt8 ×
                                                                              List UInt8 ×
                                                                                RunChain.Bls.TerminalArgumentBls.Rep
                                                                                  arg)),
                                                                        𝒜 A →
                                                                          (∀ (ω : Ω),
                                                                              RunChain.Bls.TerminalArgumentBls.repValid
                                                                                arg ω
                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                  (RunChain.Bls.advTerminal P A) ω)) →
                                                                            (∀
                                                                                (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.terminalKsSpecBls key
                                                                                      arg)),
                                                                                ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                                  ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                    RunChain.Bls.AgmRepBls
                                                                                      (RunChain.Bls.ChainParamsBLS12381.M
                                                                                        P)
                                                                                      g (τOf ω) Q
                                                                                      (rep43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)
                                                                                        (RunChain.Bls.d4Of P dec4 ET
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))
                                                                                        Q)) →
                                                                              (∀
                                                                                  (ET :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (RunChain.Bls.terminalKsSpecBls
                                                                                        key arg))
                                                                                  (E43 :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (RunChain.Bls.ks43BLS12381
                                                                                        (RunChain.Bls.TerminalArgumentBls.setting
                                                                                          arg)
                                                                                        P anch g τOf)),
                                                                                  ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                                    ℰ43
                                                                                        (RunChain.Bls.adv43 P dec4 rep43
                                                                                          A ET)
                                                                                        E43 →
                                                                                      ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                        RunChain.Bls.AgmRepBls
                                                                                          (RunChain.Bls.ChainParamsBLS12381.M
                                                                                            P)
                                                                                          g (τOf ω) Q
                                                                                          (rep32
                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                arg)
                                                                                              ω)
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              A ω)
                                                                                            (RunChain.Bls.d3Of P dec4
                                                                                              rep43 ET E43
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                  arg)
                                                                                                ω)
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))
                                                                                            Q)) →
                                                                                ∃ (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.terminalKsSpecBls key
                                                                                      arg))
                                                                                  (E43 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.ks43BLS12381
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E32 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.ks32BLS12381
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E21 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.ks21
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P))
                                                                                  (ER :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (RunChain.Bls.ksRootC
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P dV dA)),
                                                                                  ℰT (RunChain.Bls.advTerminal P A) ET ∧
                                                                                    ℰ43
                                                                                        (RunChain.Bls.adv43 P dec4 rep43
                                                                                          A ET)
                                                                                        E43 ∧
                                                                                      ℰ32
                                                                                          (RunChain.Bls.adv32 P dec4
                                                                                            rep43 rep32 A ET E43)
                                                                                          E32 ∧
                                                                                        ℰ21
                                                                                            (RunChain.Bls.adv21 P dec4
                                                                                              rep43 rep32 A ET E43 E32)
                                                                                            E21 ∧
                                                                                          ℰR
                                                                                              (RunChain.Bls.advRoot P
                                                                                                dec4 rep43 rep32 A ET
                                                                                                E43 E32 E21)
                                                                                              ER ∧
                                                                                            (Ix.Cert.Crypto.prob
                                                                                                fun (ω : Ω) =>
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
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            A ω))))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          A ω))) ∧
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
                                                                                                        RunChain.Bls.AcceptRoot
                                                                                                          P
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.Bls.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Prod.snd
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (RunChain.Bls.advRoot
                                                                                                                  P dec4
                                                                                                                  rep43
                                                                                                                  rep32
                                                                                                                  A ET
                                                                                                                  E43
                                                                                                                  E32
                                                                                                                  E21)
                                                                                                                ω)))) ∨
                                                                                                    ¬RunChain.RootChildrenOf
                                                                                                          (RunChain.Bls.ChainParamsBLS12381.sem
                                                                                                            P)
                                                                                                          (RunChain.Bls.ChainParamsBLS12381.batchClaim
                                                                                                            P)
                                                                                                          (RunChain.Bls.ChainParamsBLS12381.claimsBindStmt
                                                                                                            P)
                                                                                                          dV dA
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω))
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (RunChain.Bls.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω)) ∨
                                                                                                      Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                        kA kV idx
                                                                                                        (ER
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            (RunChain.Bls.advRoot
                                                                                                              P dec4
                                                                                                              rep43
                                                                                                              rep32 A ET
                                                                                                              E43 E32
                                                                                                              E21)
                                                                                                            ω)))) ≤
                                                                                              εQ
                                                                                                      (RunChain.budget43
                                                                                                        tA tET rc43 D) +
                                                                                                    εQ
                                                                                                      (RunChain.budget32
                                                                                                        tA tET tE43 rc32
                                                                                                        D) +
                                                                                                  (εT + εI43 + εI32 +
                                                                                                        ε21 +
                                                                                                      εR +
                                                                                                    εL) +
                                                                                                (εK + εB + εF)
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381

/--
info: @PipelineConsumer.bn254_pipeline_hypotheses_one : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : Ix.Cert.AiurCompression.AiurScsTerminalKey sha256) (arg : Ix.Cert.AiurCompression.TerminalArgument Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) ×
        Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : Ix.Cert.Compression.OuterRelation.BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P))
  (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
        (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.AiurCompression.TerminalArgument.setting arg) PS D)
  (dec4 : (ℕ → Ix.Cert.Compression.Foreign.BN254Fr) → RunChain.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
        RunChain.Data4 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
        RunChain.Data3 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
  (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost) (dV dA : StarkWire.Digest32Words)
  (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ),
  (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz
      (fun (x : ℕ)
          (x_1 :
            Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
              Ix.Cert.Crypto.OracleComp
                (Ix.Cert.Crypto.Setting.Q (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                (Ix.Cert.Crypto.Setting.R (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                Ix.Cert.Compression.Foreign.BN254Fr) =>
        True)
      fun (x : ℕ) => 1) ∧
    (∀
        (A' :
          Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
            (List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
        (ET :
          Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
            ℕ → Ix.Cert.Compression.Foreign.BN254Fr),
        (fun
                (x :
                  Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                    (List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg)) =>
              True)
            A' →
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                      (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                  (x_1 :
                    Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                      ℕ → Ix.Cert.Compression.Foreign.BN254Fr) =>
                True)
              (RunChain.advTerminal P A') ET →
            (fun (x : ℕ)
                  (x_1 :
                    Ix.Cert.Crypto.Setting.SRS
                        (Ix.Cert.Crypto.KsSpec.setting
                          (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)))
                        (Ix.Cert.Crypto.Setting.R
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)))
                        (ZMod Ix.Cert.Compression.Foreign.bn254FrModulus)) =>
                True)
              (RunChain.budget43 tA tET rc43 D)
              (Ix.Cert.Crypto.Adversary.run
                (ShplonkStageKs.rootReduction Kz
                  (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
                  (RunChain.adv43 P dec4 rep43 A' ET)))) ∧
      (∀
          (A' :
            Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
              (List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
          (ET :
            Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
              ℕ → Ix.Cert.Compression.Foreign.BN254Fr)
          (E43 :
            RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr) →
              RunChain.Data3),
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                      (List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg)) =>
                True)
              A' →
            (fun
                    (x :
                      Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                    (x_1 :
                      Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                        ℕ → Ix.Cert.Compression.Foreign.BN254Fr) =>
                  True)
                (RunChain.advTerminal P A') ET →
              (fun
                      (x :
                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                          (RunChain.Stmt43 ×
                            List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)))
                      (x_1 :
                        RunChain.Stmt43 ×
                            List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr) →
                          RunChain.Data3) =>
                    True)
                  (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                (fun (x : ℕ)
                      (x_1 :
                        Ix.Cert.Crypto.Setting.SRS
                            (Ix.Cert.Crypto.KsSpec.setting
                              (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                τOf)) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                  τOf)))
                            (Ix.Cert.Crypto.Setting.R
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g
                                  τOf)))
                            (ZMod Ix.Cert.Compression.Foreign.bn254FrModulus)) =>
                    True)
                  (RunChain.budget32 tA tET tE43 rc32 D)
                  (Ix.Cert.Crypto.Adversary.run
                    (ShplonkStageKs.rootReduction Kz
                      (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
                      (RunChain.adv32 P dec4 rep43 rep32 A' ET E43)))) ∧
        TerminalChain.PlonkBsb22KnowledgeSoundWith key arg
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.AiurCompression.terminalKsSpec key arg)) => True)
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                (x_1 : Ix.Cert.Crypto.KsSpec.Ext (Ix.Cert.AiurCompression.terminalKsSpec key arg)) =>
              True)
            1 ∧
          ShplonkStageKs.ShplonkIopKnowledgeSound
              (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
              (RunChain.view43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)) =>
                True)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf))
                  (x_1 :
                    Ix.Cert.Crypto.KsSpec.Ext
                      (RunChain.ks43BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)) =>
                True)
              1 ∧
            ShplonkStageKs.ShplonkIopKnowledgeSound
                (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                (RunChain.view32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)) =>
                  True)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf))
                    (x_1 :
                      Ix.Cert.Crypto.KsSpec.Ext
                        (RunChain.ks32BN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)) =>
                  True)
                1 ∧
              RunChain.Stage21KnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv
                          (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)) =>
                    True)
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv
                          (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P))
                      (x_1 :
                        Ix.Cert.Crypto.KsSpec.Ext
                          (RunChain.ks21 (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)) =>
                    True)
                  1 ∧
                RunChain.KzgBlake3CollisionResistant (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                    (fun
                        (x :
                          Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                            (KzgWire.ByteList × KzgWire.ByteList)) =>
                      True)
                    1 ∧
                  RunChain.Blake3CollisionResistant (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                      (fun
                          (x :
                            Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                              (List UInt8 × List UInt8)) =>
                        True)
                      1 ∧
                    RunChain.FoldChallengeBoundBN254 (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                        (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch
                        (fun
                            (x :
                              Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                (Option RunChain.FoldQuery)) =>
                          True)
                        1 ∧
                      (RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (List UInt8 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                              (x_1 :
                                Vector UInt8 32 × List UInt8 × Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                  ℕ → Ix.Cert.Compression.Foreign.BN254Fr) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (RunChain.Stmt43 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (RunChain.Stmt43 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)))
                              (x_1 :
                                RunChain.Stmt43 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr) →
                                  RunChain.Data3) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (RunChain.Stmt32 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (RunChain.Stmt32 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr)))
                              (x_1 :
                                RunChain.Stmt32 ×
                                    List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Foreign.BN254Fr) →
                                  RunChain.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit))
                              (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (KzgWire.ByteList × KzgWire.ByteList)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                  (List UInt8 × List UInt8)) =>
                            True)
                          fun
                            (x :
                              Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                (Option RunChain.FoldQuery)) =>
                          True) ∧
                        RunChain.RootChildrenKnowledgeSound (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P dV
                            dA
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (RunChain.ksRootC (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P dV
                                      dA)) =>
                              True)
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (RunChain.ksRootC (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P dV dA))
                                (x_1 :
                                  Ix.Cert.Crypto.KsSpec.Ext
                                    (RunChain.ksRootC (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P dV
                                      dA)) =>
                              True)
                            1 ∧
                          Ix.Cert.Crypto.KnowledgeSoundAgainst
                            (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                              kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                      (Ix.Cert.AiurCompression.TerminalArgument.setting arg) kA kV sysV TV idx
                                      (RunChain.ChildAcceptedInCircuit dV dA))) =>
                              True)
                            1
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one

/--
info: @PipelineConsumer.bls12381_pipeline_hypotheses_one : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : RunChain.Bls.AiurScsTerminalKeyBls sha256) (arg : RunChain.Bls.TerminalArgumentBls Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
        (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D)
  (dec4 : (ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → RunChain.Bls.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost) (dV dA : StarkWire.Digest32Words)
  (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ),
  (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz
      (fun (x : ℕ)
          (x_1 :
            Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg))
                Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) =>
        True)
      fun (x : ℕ) => 1) ∧
    (∀
        (A' :
          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
            (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
        (ET :
          Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
            ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr),
        (fun
                (x :
                  Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
              True)
            A' →
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                  (x_1 :
                    Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                      ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) =>
                True)
              (RunChain.Bls.advTerminal P A') ET →
            (fun (x : ℕ)
                  (x_1 :
                    Ix.Cert.Crypto.Setting.SRS
                        (Ix.Cert.Crypto.KsSpec.setting
                          (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)))
                        (Ix.Cert.Crypto.Setting.R
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)))
                        (ZMod Ix.Cert.Compression.Bls12381.Field.bls12381FrModulus)) =>
                True)
              (RunChain.budget43 tA tET rc43 D)
              (Ix.Cert.Crypto.Adversary.run
                (ShplonkStageKs.rootReduction Kz
                  (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                  (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) ∧
      (∀
          (A' :
            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
              (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
          (ET :
            Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
              ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
          (E43 :
            RunChain.Bls.Stmt43 ×
                List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
              RunChain.Bls.Data3),
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                True)
              A' →
            (fun
                    (x :
                      Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                    (x_1 :
                      Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                        ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) =>
                  True)
                (RunChain.Bls.advTerminal P A') ET →
              (fun
                      (x :
                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                          (RunChain.Bls.Stmt43 ×
                            List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)))
                      (x_1 :
                        RunChain.Bls.Stmt43 ×
                            List UInt8 × (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
                          RunChain.Bls.Data3) =>
                    True)
                  (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                (fun (x : ℕ)
                      (x_1 :
                        Ix.Cert.Crypto.Setting.SRS
                            (Ix.Cert.Crypto.KsSpec.setting
                              (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                  τOf)))
                            (Ix.Cert.Crypto.Setting.R
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                  τOf)))
                            (ZMod Ix.Cert.Compression.Bls12381.Field.bls12381FrModulus)) =>
                    True)
                  (RunChain.budget32 tA tET tE43 rc32 D)
                  (Ix.Cert.Crypto.Adversary.run
                    (ShplonkStageKs.rootReduction Kz
                      (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                      (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET E43)))) ∧
        RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg)) => True)
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg))
                (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg)) =>
              True)
            1 ∧
          ShplonkStageKs.ShplonkIopKnowledgeSound
              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
              (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                True)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                  (x_1 :
                    Ix.Cert.Crypto.KsSpec.Ext
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                True)
              1 ∧
            ShplonkStageKs.ShplonkIopKnowledgeSound
                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                  True)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                    (x_1 :
                      Ix.Cert.Crypto.KsSpec.Ext
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                  True)
                1 ∧
              RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv
                          (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                    True)
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P))
                      (x_1 :
                        Ix.Cert.Crypto.KsSpec.Ext
                          (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                    True)
                  1 ∧
                RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (fun
                        (x :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (KzgWire.ByteList × KzgWire.ByteList)) =>
                      True)
                    1 ∧
                  RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (fun
                          (x :
                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                              (List UInt8 × List UInt8)) =>
                        True)
                      1 ∧
                    RunChain.Bls.FoldChallengeBoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P) anch
                        (fun
                            (x :
                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                (Option RunChain.FoldQuery)) =>
                          True)
                        1 ∧
                      (RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                              (x_1 :
                                Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                  ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt43 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt43 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)))
                              (x_1 :
                                RunChain.Bls.Stmt43 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
                                  RunChain.Bls.Data3) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt32 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt32 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)))
                              (x_1 :
                                RunChain.Bls.Stmt32 ×
                                    List UInt8 ×
                                      (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
                                  RunChain.Bls.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit))
                              (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (KzgWire.ByteList × KzgWire.ByteList)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (List UInt8 × List UInt8)) =>
                            True)
                          fun
                            (x :
                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                (Option RunChain.FoldQuery)) =>
                          True) ∧
                        RunChain.Bls.RootChildrenKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)) =>
                              True)
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                                (x_1 :
                                  Ix.Cert.Crypto.KsSpec.Ext
                                    (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)) =>
                              True)
                            1 ∧
                          Ix.Cert.Crypto.KnowledgeSoundAgainst
                            (Ix.Cert.Aggr.RecursionChain.ksLeaf (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV
                              sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Adv
                                    (Ix.Cert.Aggr.RecursionChain.ksLeaf (RunChain.Bls.TerminalArgumentBls.setting arg)
                                      kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))) =>
                              True)
                            1
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one

/--
info: @PipelineConsumer.bls12381_pipeline_hypotheses_honest : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
  (arg : RunChain.Bls.TerminalArgumentBls Ω) (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
        (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
  (dec4 : (ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → RunChain.Bls.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (dV dA : StarkWire.Digest32Words) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ),
  RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg
      (fun (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg)) =>
        ∃ (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg)),
          Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg) A E)
      (Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg)) 0 ∧
    ShplonkStageKs.ShplonkIopKnowledgeSound
        (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
        (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
        (fun
            (A :
              Ix.Cert.Crypto.KsSpec.Adv
                (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
          ∃ (E :
            Ix.Cert.Crypto.KsSpec.Ext
              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)),
            Ix.Cert.Crypto.KsSpec.HonestExtractor
              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf) A E)
        (Ix.Cert.Crypto.KsSpec.HonestExtractor
          (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
        0 ∧
      ShplonkStageKs.ShplonkIopKnowledgeSound
          (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
          (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
          (fun
              (A :
                Ix.Cert.Crypto.KsSpec.Adv
                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
            ∃ (E :
              Ix.Cert.Crypto.KsSpec.Ext
                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)),
              Ix.Cert.Crypto.KsSpec.HonestExtractor
                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf) A E)
          (Ix.Cert.Crypto.KsSpec.HonestExtractor
            (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
          0 ∧
        RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
            (fun (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
              ∃ (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                Ix.Cert.Crypto.KsSpec.HonestExtractor
                  (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P) A E)
            (Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P))
            0 ∧
          RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
              (ChainModels.NoKzgBlake3Collision (RunChain.Bls.TerminalArgumentBls.setting arg)) 0 ∧
            RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                (ChainModels.NoBlake3Collision (RunChain.Bls.TerminalArgumentBls.setting arg)) 0 ∧
              RunChain.Bls.FoldChallengeBoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                  (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P) anch
                  (ChainModels.NoFoldBadBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P) anch)
                  0 ∧
                RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32
                    (fun
                        (A :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                      ChainModels.HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32 A ∧
                        ∀ (ET : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg))
                          (E43 :
                            Ix.Cert.Crypto.KsSpec.Ext
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                          (E32 :
                            Ix.Cert.Crypto.KsSpec.Ext
                              (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                          (E21 :
                            Ix.Cert.Crypto.KsSpec.Ext
                              (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                          Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg)
                              (RunChain.Bls.advTerminal P A) ET →
                            Ix.Cert.Crypto.KsSpec.HonestExtractor
                                (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
                              Ix.Cert.Crypto.KsSpec.HonestExtractor
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)
                                  (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                                Ix.Cert.Crypto.KsSpec.HonestExtractor
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)
                                    (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                                  ∃ (ER :
                                    Ix.Cert.Crypto.KsSpec.Ext
                                      (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)),
                                    Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                                      (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA
                                      kV sysV TV idx
                                      (fun
                                          (x :
                                            Ix.Cert.Crypto.KsSpec.Stmt
                                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                dA))
                                          (cs :
                                            Ix.Cert.Crypto.KsSpec.Wit
                                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                dA)) =>
                                        cs)
                                      (RunChain.Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER)
                    (fun
                        (B :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                      ∃ (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg)),
                        Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg) B E)
                    (Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg))
                    (fun
                        (B :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (RunChain.Bls.Stmt43 ×
                              List UInt8 ×
                                (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr))) =>
                      ∃ (E :
                        Ix.Cert.Crypto.KsSpec.Ext
                          (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)),
                        Ix.Cert.Crypto.KsSpec.HonestExtractor
                          (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf) B E)
                    (Ix.Cert.Crypto.KsSpec.HonestExtractor
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                    (fun
                        (B :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (RunChain.Bls.Stmt32 ×
                              List UInt8 ×
                                (KzgWire.G1Point → Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr))) =>
                      ∃ (E :
                        Ix.Cert.Crypto.KsSpec.Ext
                          (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)),
                        Ix.Cert.Crypto.KsSpec.HonestExtractor
                          (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf) B E)
                    (Ix.Cert.Crypto.KsSpec.HonestExtractor
                      (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                    (fun
                        (B :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                      ∃ (E :
                        Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                        Ix.Cert.Crypto.KsSpec.HonestExtractor
                          (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P) B E)
                    (Ix.Cert.Crypto.KsSpec.HonestExtractor
                      (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P))
                    (ChainModels.NoKzgBlake3Collision (RunChain.Bls.TerminalArgumentBls.setting arg))
                    (ChainModels.NoBlake3Collision (RunChain.Bls.TerminalArgumentBls.setting arg))
                    (ChainModels.NoFoldBadBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P) anch) ∧
                  RunChain.Bls.RootChildrenKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA
                      (fun
                          (B :
                            Ix.Cert.Crypto.KsSpec.Adv
                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)) =>
                        ∃ (E :
                          Ix.Cert.Crypto.KsSpec.Ext
                            (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)),
                          Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                            (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA kV sysV TV
                            idx
                            (fun
                                (x :
                                  Ix.Cert.Crypto.KsSpec.Stmt
                                    (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                                (cs :
                                  Ix.Cert.Crypto.KsSpec.Wit
                                    (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)) =>
                              cs)
                            B E)
                      (Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                        (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA kV sysV TV idx
                        fun
                          (x :
                            Ix.Cert.Crypto.KsSpec.Stmt
                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                          (cs :
                            Ix.Cert.Crypto.KsSpec.Wit
                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)) =>
                        cs)
                      0 ∧
                    (∀
                        (A :
                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                        (ET : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg))
                        (E43 :
                          Ix.Cert.Crypto.KsSpec.Ext
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                        (E32 :
                          Ix.Cert.Crypto.KsSpec.Ext
                            (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                        (E21 :
                          Ix.Cert.Crypto.KsSpec.Ext
                            (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                        (ChainModels.HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32 A ∧
                            ∀ (ET : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg))
                              (E43 :
                                Ix.Cert.Crypto.KsSpec.Ext
                                  (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf))
                              (E32 :
                                Ix.Cert.Crypto.KsSpec.Ext
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf))
                              (E21 :
                                Ix.Cert.Crypto.KsSpec.Ext
                                  (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                              Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg)
                                  (RunChain.Bls.advTerminal P A) ET →
                                Ix.Cert.Crypto.KsSpec.HonestExtractor
                                    (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                      τOf)
                                    (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
                                  Ix.Cert.Crypto.KsSpec.HonestExtractor
                                      (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                        τOf)
                                      (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                                    Ix.Cert.Crypto.KsSpec.HonestExtractor
                                        (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)
                                        (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                                      ∃ (ER :
                                        Ix.Cert.Crypto.KsSpec.Ext
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                            dA)),
                                        Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)
                                          kA kV sysV TV idx
                                          (fun
                                              (x :
                                                Ix.Cert.Crypto.KsSpec.Stmt
                                                  (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                    dV dA))
                                              (cs :
                                                Ix.Cert.Crypto.KsSpec.Wit
                                                  (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                    dV dA)) =>
                                            cs)
                                          (RunChain.Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) →
                          Ix.Cert.Crypto.KsSpec.HonestExtractor (RunChain.Bls.terminalKsSpecBls key arg)
                              (RunChain.Bls.advTerminal P A) ET →
                            Ix.Cert.Crypto.KsSpec.HonestExtractor
                                (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
                              Ix.Cert.Crypto.KsSpec.HonestExtractor
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)
                                  (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                                Ix.Cert.Crypto.KsSpec.HonestExtractor
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)
                                    (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                                  ∃ (ER :
                                    Ix.Cert.Crypto.KsSpec.Ext
                                      (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)),
                                    Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                                      (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA
                                      kV sysV TV idx
                                      (fun
                                          (x :
                                            Ix.Cert.Crypto.KsSpec.Stmt
                                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                dA))
                                          (cs :
                                            Ix.Cert.Crypto.KsSpec.Wit
                                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                                dA)) =>
                                        cs)
                                      (RunChain.Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) ∧
                      Ix.Cert.Crypto.KnowledgeSoundAgainst
                          (Ix.Cert.Aggr.RecursionChain.ksLeaf (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV sysV
                            TV idx (RunChain.ChildAcceptedInCircuit dV dA))
                          (Ix.Cert.Crypto.KsSpec.HonestAdversary
                            (Ix.Cert.Aggr.RecursionChain.ksLeaf (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV
                              sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA)))
                          0 ∧
                        ∀
                          (B :
                            Ix.Cert.Crypto.KsSpec.Adv
                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                          (E :
                            Ix.Cert.Crypto.KsSpec.Ext
                              (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)),
                          (∃ (E' :
                              Ix.Cert.Crypto.KsSpec.Ext
                                (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)),
                              Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                                (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA kV sysV
                                TV idx
                                (fun
                                    (x :
                                      Ix.Cert.Crypto.KsSpec.Stmt
                                        (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                                    (cs :
                                      Ix.Cert.Crypto.KsSpec.Wit
                                        (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                          dA)) =>
                                  cs)
                                B E') →
                            Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
                                (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA kV sysV
                                TV idx
                                (fun
                                    (x :
                                      Ix.Cert.Crypto.KsSpec.Stmt
                                        (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                                    (cs :
                                      Ix.Cert.Crypto.KsSpec.Wit
                                        (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                          dA)) =>
                                  cs)
                                B E →
                              Ix.Cert.Crypto.KsSpec.HonestAdversary
                                (Ix.Cert.Aggr.RecursionChain.ksLeaf (RunChain.Bls.TerminalArgumentBls.setting arg) kA kV
                                  sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
                                (Ix.Cert.Aggr.RecursionChain.leafAdv
                                  (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA) kA kV
                                  sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA)
                                  (fun
                                      (x :
                                        Ix.Cert.Crypto.KsSpec.Stmt
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA))
                                      (cs :
                                        Ix.Cert.Crypto.KsSpec.Wit
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV
                                            dA)) =>
                                    cs)
                                  B E)
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest

/--
info: @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω]
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (Kr : Ix.Cert.Crypto.KsSpec Ω)
  (childrenOf : Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ (ω : Ω) (x : Ix.Cert.Crypto.KsSpec.Stmt Kr) (w : Ix.Cert.Crypto.KsSpec.Wit Kr),
      Ix.Cert.Crypto.KsSpec.rel Kr ω x w → ∀ c ∈ childrenOf x w, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    ∀ {𝒜r : Ix.Cert.Crypto.KsSpec.Adv Kr → Prop} {ℰr : Ix.Cert.Crypto.KsSpec.ExtClass Kr} {εr : ℝ},
      Ix.Cert.Crypto.KnowledgeSoundWith Kr 𝒜r ℰr εr →
        ∀
          {𝒜l :
            Ix.Cert.Crypto.KsSpec.Adv
                (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV idx Acc) →
              Prop}
          {εl : ℝ},
          Ix.Cert.Crypto.KnowledgeSoundAgainst
              (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV idx Acc) 𝒜l εl →
            (∀ (A : Ix.Cert.Crypto.KsSpec.Adv Kr) (E : Ix.Cert.Crypto.KsSpec.Ext Kr),
                𝒜r A → ℰr A E → 𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E)) →
              ∀ (A : Ix.Cert.Crypto.KsSpec.Adv Kr),
                𝒜r A →
                  Ix.Cert.Crypto.KsSpec.Algebraic Kr A →
                    ∀ {T C : Ω → Prop} {ε : ℝ},
                      (Ix.Cert.Crypto.prob fun (ω : Ω) => T ω ∧ ¬C ω) ≤ ε →
                        (∀ (ω : Ω),
                            C ω →
                              Ix.Cert.Crypto.KsSpec.verify Kr ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
                          ∃ (E : Ix.Cert.Crypto.KsSpec.Ext Kr),
                            ℰr A E ∧
                              (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                  T ω ∧
                                    (¬C ω ∨
                                      ¬Ix.Cert.Crypto.KsSpec.rel Kr ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                            (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                        Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                          (childrenOf (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                            (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                                ε + (εr + εl)
-/
#guard_msgs in
#check @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound

/--
info: @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω]
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (Kr : Ix.Cert.Crypto.KsSpec Ω)
  (childrenOf : Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ (ω : Ω) (x : Ix.Cert.Crypto.KsSpec.Stmt Kr) (w : Ix.Cert.Crypto.KsSpec.Wit Kr),
      Ix.Cert.Crypto.KsSpec.rel Kr ω x w → ∀ c ∈ childrenOf x w, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    ∀ {𝒜r : Ix.Cert.Crypto.KsSpec.Adv Kr → Prop} {ℰr : Ix.Cert.Crypto.KsSpec.ExtClass Kr} {εr : ℝ},
      Ix.Cert.Crypto.KnowledgeSoundWith Kr 𝒜r ℰr εr →
        ∀
          {𝒜l :
            Ix.Cert.Crypto.KsSpec.Adv
                (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV idx Acc) →
              Prop}
          {εl : ℝ},
          Ix.Cert.Crypto.KnowledgeSoundAgainst
              (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV idx Acc) 𝒜l εl →
            (∀ (A : Ix.Cert.Crypto.KsSpec.Adv Kr) (E : Ix.Cert.Crypto.KsSpec.Ext Kr),
                𝒜r A → ℰr A E → 𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E)) →
              ∀ (A : Ix.Cert.Crypto.KsSpec.Adv Kr),
                𝒜r A →
                  Ix.Cert.Crypto.KsSpec.Algebraic Kr A →
                    ∃ (E : Ix.Cert.Crypto.KsSpec.Ext Kr),
                      ℰr A E ∧
                        (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                            Ix.Cert.Crypto.KsSpec.verify Kr ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) ∧
                              (¬Ix.Cert.Crypto.KsSpec.rel Kr ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                    (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                  (childrenOf (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                                    (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                          εr + εl
-/
#guard_msgs in
#check @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound

/--
info: @PipelineConsumer.pipeline_new_assumptions_one : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254) (dV dA : StarkWire.Digest32Words) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ),
  RunChain.RootChildrenKnowledgeSound S P dV dA
      (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA)) => True)
      (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA))
          (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)) =>
        True)
      1 ∧
    Ix.Cert.Crypto.KnowledgeSoundAgainst
        (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
        (fun
            (x :
              Ix.Cert.Crypto.KsSpec.Adv
                (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))) =>
          True)
        1 ∧
      ∀ (B : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA))
        (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)),
        True →
          True →
            (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting (RunChain.ksRootC S P dV dA))
                        kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))) =>
                True)
              (Ix.Cert.Aggr.RecursionChain.leafAdv (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
                (RunChain.ChildAcceptedInCircuit dV dA)
                (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                    (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
                  cs)
                B E)
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one

/--
info: @PipelineConsumer.pipeline_new_assumptions_honest : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254) (dV dA : StarkWire.Digest32Words) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ),
  RunChain.RootChildrenKnowledgeSound S P dV dA
      (fun (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA)) =>
        ∃ (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)),
          Ix.Cert.Aggr.RecursionChain.HonestRootExtractor (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
            (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
              cs)
            A E)
      (Ix.Cert.Aggr.RecursionChain.HonestRootExtractor (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
        fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
          (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
        cs)
      0 ∧
    Ix.Cert.Crypto.KnowledgeSoundAgainst
        (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
        (Ix.Cert.Crypto.KsSpec.HonestAdversary
          (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA)))
        0 ∧
      ∀ (B : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA))
        (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)),
        (∃ (E' : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)),
            Ix.Cert.Aggr.RecursionChain.HonestRootExtractor (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
              (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                  (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
                cs)
              B E') →
          Ix.Cert.Aggr.RecursionChain.HonestRootExtractor (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
              (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                  (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
                cs)
              B E →
            Ix.Cert.Crypto.KsSpec.HonestAdversary
              (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
              (Ix.Cert.Aggr.RecursionChain.leafAdv (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
                (RunChain.ChildAcceptedInCircuit dV dA)
                (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                    (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
                  cs)
                B E)
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest

/--
info: @PipelineConsumer.not_pipeline_new_assumptions_all : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254) (dV dA : StarkWire.Digest32Words) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) [Nonempty Ω] {ε : ℝ},
  ε < 1 →
    ((∃ (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
          (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → RunChain.ChildAcceptedInCircuit dV dA c) ∧
            ∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) →
        ¬Ix.Cert.Crypto.KnowledgeSoundAgainst
            (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))
            (fun
                (x :
                  Ix.Cert.Crypto.KsSpec.Adv
                    (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA))) =>
              True)
            ε) ∧
      ∀ (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRootC S P dV dA))
        (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA)),
        (∀ (ω : Ω),
            RunChain.AcceptRoot P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
              (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
          (∀ (ω : Ω) (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)),
              ¬Ix.Cert.Crypto.KsSpec.rel (RunChain.ksRootC S P dV dA) ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  cs) →
            ¬RunChain.RootChildrenKnowledgeSound S P dV dA
                (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA)) => True) ℰ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all

/--
info: @PipelineConsumer.pipeline_old_leaf_closure_contradictory : ∀ {Ω : Type} [inst : Fintype Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254) (dV dA : StarkWire.Digest32Words)
  (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) [Nonempty Ω]
  (B : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRootC S P dV dA))
  {𝒜L :
    Ix.Cert.Crypto.KsSpec.Adv
        (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA)) →
      Prop}
  {εL : ℝ},
  Ix.Cert.Crypto.KnowledgeSoundAgainst
      (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx (RunChain.ChildAcceptedInCircuit dV dA)) 𝒜L εL →
    (∀ (E : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRootC S P dV dA)),
        𝒜L
          (Ix.Cert.Aggr.RecursionChain.leafAdv (RunChain.ksRootC S P dV dA) kA kV sysV TV idx
            (RunChain.ChildAcceptedInCircuit dV dA)
            (fun (x : Ix.Cert.Crypto.KsSpec.Stmt (RunChain.ksRootC S P dV dA))
                (cs : Ix.Cert.Crypto.KsSpec.Wit (RunChain.ksRootC S P dV dA)) =>
              cs)
            B E)) →
      εL < 1 →
        ∀ (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
          (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → RunChain.ChildAcceptedInCircuit dV dA c) →
            (∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) → False
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory

/--
info: @PipelineConsumer.pipeline_event_not_trivial : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (T NR AR Rel Cons : Ω → Prop),
  (∀ (ω : Ω), T ω) →
    (∀ (ω : Ω), ¬NR ω) →
      ∀ {ε : ℝ}, ε < 1 → ¬(Ix.Cert.Crypto.prob fun (ω : Ω) => T ω ∧ (¬(NR ω ∧ AR ω) ∨ ¬Rel ω ∨ Cons ω)) ≤ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial

/--
info: @[reducible] def Ix.Cert.Aggr.RecursionChain.ksLeaf : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    Cryptix.CertiFRI.P3.Wire.Key →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
          Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks →
            ℕ → (Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
    (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
    (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ)
    (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop) =>
  { setting := S, Stmt := List Ix.Cert.Aggr.Recursion.ByteNode, Proof := Unit, Rep := Unit, Wit := Unit,
    verify := fun (x : Ω) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) (x_1 : Unit) =>
      ∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c,
    repValid := fun (x : Ω) (x_1 : List Ix.Cert.Aggr.Recursion.ByteNode × Unit × Unit) => True,
    rel := fun (x : Ω) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) (x_1 : Unit) =>
      ∀ c ∈ cs, Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c }
-/
#guard_msgs in
#print Ix.Cert.Aggr.RecursionChain.ksLeaf

/--
info: def Ix.Cert.Aggr.RecursionChain.leafAdv : {Ω : Type} →
  (Kr : Ix.Cert.Crypto.KsSpec Ω) →
    (kA kV : Cryptix.CertiFRI.P3.Wire.Key) →
      (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) →
        (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) →
          (idx : ℕ) →
            (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop) →
              (Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode) →
                Ix.Cert.Crypto.KsSpec.Adv Kr →
                  Ix.Cert.Crypto.KsSpec.Ext Kr →
                    Ix.Cert.Crypto.KsSpec.Adv
                      (Ix.Cert.Aggr.RecursionChain.ksLeaf (Ix.Cert.Crypto.KsSpec.setting Kr) kA kV sysV TV idx Acc) :=
fun {Ω : Type} (Kr : Ix.Cert.Crypto.KsSpec Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
    (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
    (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ)
    (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
    (childrenOf : Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode)
    (A : Ix.Cert.Crypto.KsSpec.Adv Kr) (E : Ix.Cert.Crypto.KsSpec.Ext Kr) =>
  Ix.Cert.Crypto.Adversary.post A
    fun (x : Ix.Cert.Crypto.Setting.SRS (Ix.Cert.Crypto.KsSpec.setting Kr))
      (o : Ix.Cert.Crypto.KsSpec.Stmt Kr × Ix.Cert.Crypto.KsSpec.Proof Kr × Ix.Cert.Crypto.KsSpec.Rep Kr) =>
    (childrenOf (Prod.fst o) (E o), (), ())
-/
#guard_msgs in
#print Ix.Cert.Aggr.RecursionChain.leafAdv

/--
info: def Ix.Cert.Aggr.RecursionChain.HonestRootExtractor : {Ω : Type} →
  (Kr : Ix.Cert.Crypto.KsSpec Ω) →
    Cryptix.CertiFRI.P3.Wire.Key →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
          Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks →
            ℕ →
              (Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode) →
                Ix.Cert.Crypto.KsSpec.ExtClass Kr :=
fun {Ω : Type} (Kr : Ix.Cert.Crypto.KsSpec Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
    (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
    (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ)
    (childrenOf : Ix.Cert.Crypto.KsSpec.Stmt Kr → Ix.Cert.Crypto.KsSpec.Wit Kr → List Ix.Cert.Aggr.Recursion.ByteNode)
    (A : Ix.Cert.Crypto.KsSpec.Adv Kr) (E : Ix.Cert.Crypto.KsSpec.Ext Kr) =>
  ∀ (ω : Ω),
    Ix.Cert.Crypto.KsSpec.rel Kr ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
        (E (Ix.Cert.Crypto.Adversary.output A ω)) ∧
      ∀ c ∈ childrenOf (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) (E (Ix.Cert.Crypto.Adversary.output A ω)),
        Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c
-/
#guard_msgs in
#print Ix.Cert.Aggr.RecursionChain.HonestRootExtractor

end IxCCAiur.Compression.PipelineAudit
