import Ix.Cert.IxVMBridge.EndToEnd
import Ix.Cert.IxVMBridge.Displayed
import Ix.Cert.IxVMBridge.RootFacts

set_option autoImplicit false

/-! # Axioms of the IxVM end-to-end statements

Pins the axioms the headline statements of `Ix.Cert.IxVMBridge` reach. A change fails the
build. -/

/-- info: 'Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase

/-- info: 'Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase

/-- info: 'Ix.Cert.IxVMBridge.prob_twoBatch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.prob_twoBatch_le

/-- info: 'Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end

/-- info: 'Ix.Cert.IxVMBridge.claimsFor_ixvmClaimsBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.claimsFor_ixvmClaimsBytes

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks

/-! ## The statements of the headline theorems -/

/--
info: @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end : ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx),
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
            key.toPinnedSystem = some sys →
              Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] →
                  key.params.logBlowup = 2 →
                    128 ≤ key.params.numQueries →
                      key.params.queryPowBits = 20 →
                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                          (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                              Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
                                Ix.Cert.MultiStark.Pinned.batchPolicyOk key
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true ∧
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                      Cryptix.CertiFRI.P3.Encoding.keyedDigest vkBytes claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                            (∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest)
                                (claimsBytes messagesBytes proofBytes : ByteArray),
                                (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes
                                    messagesBytes proofBytes =
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G
                                    (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes messagesBytes proofBytes) ∧
                              Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key
                                    (Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T) =
                                  key ∧
                                have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                                have N :=
                                  Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        ByteArray →
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad
                                                Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (outB outA : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
                                                    Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
                                                      ∃ dB dA,
                                                        Ix.Cert.IxVMBridge.ClaimsFor idx dB (outB out.1.2.1).1 ∧
                                                          Ix.Cert.IxVMBridge.ClaimsFor idx dA (outA out.1.2.1).1 ∧
                                                            ¬Ix.Cert.IxVMBridge.Consumer2 dA dB)
                                                (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM key sys T adv outB outA)
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W +
                                                Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ
                                                  (Q + (NT + N)) (W + (NT + N) * (P.bounds.shards + 1))
-/
#guard_msgs in
#check @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end

/--
info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey : ∀ {groups : List (String × List String)} {id : String → Except String ℕ}
  {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          ∀
            (R :
              Ix.Cert.IxVMBridge.RootFacts cert
                (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                Ix.Cert.MultiStark.FormalKey.entryIndex),
            have T :=
              Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                    (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
            key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
              Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex)
-/
#guard_msgs in
#check @Ix.Cert.IxVMBridge.ixvmLink_formalKey

/--
info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks : ∀ {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
  {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          Ix.Cert.IxVMBridge.rootChecksB cert
                (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                Ix.Cert.MultiStark.FormalKey.entryIndex =
              true →
            have T :=
              Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                    (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
            key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
              Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex)
-/
#guard_msgs in
#check @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks

/--
info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks : ∀ {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
  {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          Ix.Cert.IxVMBridge.rootChecksB cert
                (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                Ix.Cert.MultiStark.FormalKey.entryIndex =
              true →
            have T :=
              Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                    (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
            key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
              Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex)
-/
#guard_msgs in
#check @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks

/-- info: 'Ix.Claim.de_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Claim.de_ser

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness_displayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness_displayed
