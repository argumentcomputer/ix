import Ix.Cert.Aggr.RecursionChain

set_option pp.deepTerms true
set_option pp.maxSteps 100000000

set_option autoImplicit false

/-! # Audit surface of the leaf crossing (`Ix.Cert.Aggr.RecursionChainAudit`)

Full-statement locks (`pp.deepTerms true`) and axiom pins for `Ix.Cert.Aggr.RecursionChain` and
`Ix.Cert.Crypto.ExtractionWith`: the leaf argument `ksLeaf` (verifier: the circuit's child check;
relation: `VmChildStatement`), the consumer event, the leaf adversary, the composition theorems
(closure only under extractors of the root's extractor class), the controls, and the negative
result `not_leaf_closure_all_extractors`. Axioms: `[propext, Classical.choice, Quot.sound]` at
most.
-/

/-- info: @[reducible] def Ix.Cert.Aggr.RecursionChain.ksLeaf : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    Cryptix.CertiFRI.P3.Wire.Key →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
          Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks →
            ℕ → (Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω} S kA kV sysV TV idx Acc =>
  { setting := S, Stmt := List Ix.Cert.Aggr.Recursion.ByteNode, Proof := Unit, Rep := Unit, Wit := Unit,
    verify := fun x cs x_1 => ∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c,
    repValid := fun x x_1 => True,
    rel := fun x cs x_1 => ∀ c ∈ cs, Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c } -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.ksLeaf
/-- info: def Ix.Cert.Aggr.RecursionChain.consumerFailsList : Cryptix.CertiFRI.P3.Wire.Key →
  Cryptix.CertiFRI.P3.Wire.Key → ℕ → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun kA kV idx cs =>
  (∃ n ∈ cs,
      ∃ dd,
        Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n ∧
          Ix.Cert.IxVMBridge.ClaimsFor idx dd n.2.1 ∧ ¬Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds dd) ∨
    ∃ nB ∈ cs,
      ∃ nA ∈ cs,
        ∃ dB dA,
          Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nB ∧
            Ix.Cert.IxVMBridge.ClaimsFor idx dB nB.2.1 ∧
              Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nA ∧
                Ix.Cert.IxVMBridge.ClaimsFor idx dA nA.2.1 ∧ ¬Ix.Cert.IxVMBridge.Consumer2 dA dB -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.consumerFailsList
/-- info: def Ix.Cert.Aggr.RecursionChain.leafAdv : {Ω : Type} →
  (Kr : Ix.Cert.Crypto.KsSpec Ω) →
    (kA kV : Cryptix.CertiFRI.P3.Wire.Key) →
      (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) →
        (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) →
          (idx : ℕ) →
            (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop) →
              (Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode) →
                Kr.Adv → Kr.Ext → (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv :=
fun {Ω} Kr kA kV sysV TV idx Acc childrenOf A E =>
  Ix.Cert.Crypto.Adversary.post A fun x o => (childrenOf o.1 (E o), (), ()) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.leafAdv
/-- info: def Ix.Cert.Aggr.RecursionChain.HonestRootExtractor : {Ω : Type} →
  (Kr : Ix.Cert.Crypto.KsSpec Ω) →
    Cryptix.CertiFRI.P3.Wire.Key →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
          Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks →
            ℕ → (Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode) → Kr.ExtClass :=
fun {Ω} Kr kA kV sysV TV idx childrenOf A E =>
  ∀ (ω : Ω),
    Kr.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1 (E (Ix.Cert.Crypto.Adversary.output A ω)) ∧
      ∀ c ∈ childrenOf (Ix.Cert.Crypto.Adversary.output A ω).1 (E (Ix.Cert.Crypto.Adversary.output A ω)),
        Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.HonestRootExtractor
/-- info: def Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement : Cryptix.CertiFRI.P3.Wire.Key →
  Cryptix.CertiFRI.P3.Wire.Key →
    Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
      Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks → ℕ → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun kA kV sysV TV idx c =>
  Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c →
    ∀ (d : Ix.Cert.IxVMBridge.Digest16),
      Ix.Cert.IxVMBridge.ClaimsFor idx d c.2.1 →
        Ix.Cert.Aggr.RecursionConsumer.LeafFacts kV sysV TV idx d
          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf c.2.2).batch.preamble -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement
/-- info: def Ix.Cert.Crypto.KnowledgeSoundWith : {Ω : Type} →
  [Fintype Ω] → (K : Ix.Cert.Crypto.KsSpec Ω) → (K.Adv → Prop) → K.ExtClass → ℝ → Prop :=
fun {Ω} [Fintype Ω] K 𝒜 ℰ ε =>
  ∀ (A : K.Adv), 𝒜 A → K.Algebraic A → ∃ E, ℰ A E ∧ Ix.Cert.Crypto.prob (K.FailEvent A E) ≤ ε -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Crypto.KnowledgeSoundWith
/-- info: def Ix.Cert.Crypto.KsSpec.HonestExtractor : {Ω : Type} → (K : Ix.Cert.Crypto.KsSpec Ω) → K.Adv → K.Ext → Prop :=
fun {Ω} K A E => ∀ (ω : Ω), K.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1 (E (Ix.Cert.Crypto.Adversary.output A ω)) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Crypto.KsSpec.HonestExtractor
/-- info: @Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_statement : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) {cs : List Ix.Cert.Aggr.Recursion.ByteNode},
  (∀ c ∈ cs, Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) →
    ¬Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx cs -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_statement
/-- info: @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω] {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (Kr : Ix.Cert.Crypto.KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ (ω : Ω) (x : Kr.Stmt) (w : Kr.Wit),
      Kr.rel ω x w → ∀ c ∈ childrenOf x w, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    ∀ {𝒜r : Kr.Adv → Prop} {ℰr : Kr.ExtClass} {εr : ℝ},
      Ix.Cert.Crypto.KnowledgeSoundWith Kr 𝒜r ℰr εr →
        ∀ {𝒜l : (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ},
          Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l
              εl →
            (∀ (A : Kr.Adv) (E : Kr.Ext),
                𝒜r A → ℰr A E → 𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E)) →
              ∀ (A : Kr.Adv),
                𝒜r A →
                  Kr.Algebraic A →
                    ∃ E,
                      ℰr A E ∧
                        (Ix.Cert.Crypto.prob fun ω =>
                            Kr.verify ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                (Ix.Cert.Crypto.Adversary.output A ω).2.1 ∧
                              (¬Kr.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                    (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                  (childrenOf (Ix.Cert.Crypto.Adversary.output A ω).1
                                    (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                          εr + εl -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound
/-- info: @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω] {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (Kr : Ix.Cert.Crypto.KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ (ω : Ω) (x : Kr.Stmt) (w : Kr.Wit),
      Kr.rel ω x w → ∀ c ∈ childrenOf x w, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    ∀ {𝒜r : Kr.Adv → Prop} {ℰr : Kr.ExtClass} {εr : ℝ},
      Ix.Cert.Crypto.KnowledgeSoundWith Kr 𝒜r ℰr εr →
        ∀ {𝒜l : (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ},
          Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l
              εl →
            (∀ (A : Kr.Adv) (E : Kr.Ext),
                𝒜r A → ℰr A E → 𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E)) →
              ∀ (A : Kr.Adv),
                𝒜r A →
                  Kr.Algebraic A →
                    ∀ {T C : Ω → Prop} {ε : ℝ},
                      (Ix.Cert.Crypto.prob fun ω => T ω ∧ ¬C ω) ≤ ε →
                        (∀ (ω : Ω),
                            C ω →
                              Kr.verify ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                (Ix.Cert.Crypto.Adversary.output A ω).2.1) →
                          ∃ E,
                            ℰr A E ∧
                              (Ix.Cert.Crypto.prob fun ω =>
                                  T ω ∧
                                    (¬C ω ∨
                                      ¬Kr.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                            (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                        Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                          (childrenOf (Ix.Cert.Crypto.Adversary.output A ω).1
                                            (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                                ε + (εr + εl) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound
/-- info: @Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest : ∀ {Ω : Type} [inst : Fintype Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop),
  Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx Acc)
    (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx Acc).HonestAdversary 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest
/-- info: @Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    (∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) →
      ∀ {ε : ℝ},
        ε < 1 →
          ¬Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx Acc)
              (fun x => True) ε -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all
/-- info: @Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest : ∀ {Ω : Type} [inst : Fintype Ω] (Kr : Ix.Cert.Crypto.KsSpec Ω)
  (kA kV : Cryptix.CertiFRI.P3.Wire.Key) (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode),
  Ix.Cert.Crypto.KnowledgeSoundWith Kr
      (fun A => ∃ E, Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E)
      (Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf) 0 ∧
    Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc)
        (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary 0 ∧
      ∀ (A : Kr.Adv) (E : Kr.Ext),
        (∃ E', Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E') →
          Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E →
            (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary
              (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest
/-- info: @Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest_with_false_accept : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (Kr : Ix.Cert.Crypto.KsSpec Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode) (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
    (∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) →
      ∀ {ε : ℝ},
        ε < 1 →
          ¬Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc)
                (fun x => True) ε ∧
            Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc)
                (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary 0 ∧
              Ix.Cert.Crypto.KnowledgeSoundWith Kr
                (fun A => ∃ E, Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E)
                (Ix.Cert.Aggr.RecursionChain.HonestRootExtractor Kr kA kV sysV TV idx childrenOf) 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest_with_false_accept
/-- info: @Ix.Cert.Aggr.RecursionChain.not_leaf_closure_all_extractors : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ} (Acc : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (Kr : Ix.Cert.Crypto.KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode) (A : Kr.Adv)
  {𝒜l : (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ},
  Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l εl →
    (∀ (E : Kr.Ext), 𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV idx Acc childrenOf A E)) →
      εl < 1 →
        ∀ (w : Kr.Wit) (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
          (∀ (x : Kr.Stmt), childrenOf x w = cs) →
            (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Acc c) →
              (∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) → False -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.not_leaf_closure_all_extractors
/-- info: 'Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_statement
/-- info: 'Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound
/-- info: 'Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound
/-- info: 'Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest
/-- info: 'Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all
/-- info: 'Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest
/-- info: 'Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest_with_false_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest_with_false_accept
/-- info: 'Ix.Cert.Aggr.RecursionChain.not_leaf_closure_all_extractors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.not_leaf_closure_all_extractors
/-- info: 'Ix.Cert.Crypto.knowledgeSoundWith_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Crypto.knowledgeSoundWith_honest
/-- info: 'Ix.Cert.Crypto.not_knowledgeSoundWith_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Crypto.not_knowledgeSoundWith_of_false_accept
/-- info: 'Ix.Cert.Crypto.knowledgeSoundWith_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Crypto.knowledgeSoundWith_top_iff
