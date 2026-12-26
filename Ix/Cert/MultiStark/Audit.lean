import Ix.Cert.MultiStark.EndToEnd
import Ix.Cert.MultiStark.IxVMABridge
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.PinnedSoundness
import Ix.Cert.MultiStark.ConsumerChecks
import Ix.Cert.MultiStark.FixedTables
import Ix.Cert.MultiStark.OuterChecks
import Ix.Cert.MultiStark.OuterZkChecks
import Ix.Cert.MultiStark.OuterSound
import Ix.Cert.MultiStark.OuterZkSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound

/-! # Multi-STARK Soundness Audit Surface (`Ix.Cert.MultiStark.Audit`)

Verifies that every headline theorem in the certified Multi-STARK / CertiFRI
stack depends ONLY on the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `bv_decide`, zero custom axioms).
-/

-- Gap 1a: Goldilocks field model & WellFormed
/--
info: Ix.Cert.MultiStark.goldilocksFieldModel : Cryptix.CertiFRI.Exec.FieldModel Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiFRI.P3.GoldilocksExt3 Ix.Cert.MultiStark.K
-/
#guard_msgs in #check @Ix.Cert.MultiStark.goldilocksFieldModel
/--
info: Ix.Cert.MultiStark.goldilocksWellFormed : ∀ (params : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape),
  Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape ≤ 32 →
    Cryptix.CertiFRI.Exec.WellFormed Ix.Cert.MultiStark.goldilocksFieldModel params shape
-/
#guard_msgs in #check @Ix.Cert.MultiStark.goldilocksWellFormed
/-- info: 'Ix.Cert.MultiStark.goldilocksWellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.goldilocksWellFormed

-- BLAKE3 pure-specification parity (plain mode only; the keyed `derive_key` hashers of v6 are not covered)
/--
info: Ix.Cert.MultiStark.blake3_eq_pure : ∀ (bytes : ByteArray),
  Cryptix.CertiFRI.P3.blake3 bytes = { data := (Blake3.Pure.digest bytes.data.toList).toArray }
-/
#guard_msgs in #check @Ix.Cert.MultiStark.blake3_eq_pure
/--
info: Ix.Cert.MultiStark.hashPair_eq_pure : ∀ (a b : Cryptix.CertiFRI.P3.Digest),
  (Cryptix.CertiFRI.P3.Blake3.hashPair a b).toBytes =
    { data := (Blake3.Pure.digest (a.toBytes ++ b.toBytes).data.toList).toArray }
-/
#guard_msgs in #check @Ix.Cert.MultiStark.hashPair_eq_pure
/--
info: Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure : ∀ (row : Array Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiFRI.P3.baseHasher.hashRows row).toBytes =
    { data := (Blake3.Pure.digest (Cryptix.CertiFRI.P3.Hashers.rowBytes row).data.toList).toArray }
-/
#guard_msgs in #check @Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure
/--
info: Ix.Cert.MultiStark.extHasher_hashRows_eq_pure : ∀ (row : Array Cryptix.CertiFRI.P3.GoldilocksExt),
  (Cryptix.CertiFRI.P3.extHasher.hashRows row).toBytes =
    { data := (Blake3.Pure.digest (Cryptix.CertiFRI.P3.Hashers.extRowBytes row).data.toList).toArray }
-/
#guard_msgs in #check @Ix.Cert.MultiStark.extHasher_hashRows_eq_pure
/--
info: Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure : ∀ (row : Array Cryptix.CertiFRI.P3.GoldilocksExt3),
  (Cryptix.CertiFRI.P3.ext3Hasher.hashRows row).toBytes =
    { data := (Blake3.Pure.digest (Cryptix.CertiFRI.P3.Hashers.ext3RowBytes row).data.toList).toArray }
-/
#guard_msgs in #check @Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure
/-- info: 'Ix.Cert.MultiStark.blake3_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.blake3_eq_pure
/-- info: 'Ix.Cert.MultiStark.hashPair_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.hashPair_eq_pure
/-- info: 'Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure
/-- info: 'Ix.Cert.MultiStark.extHasher_hashRows_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.extHasher_hashRows_eq_pure
/-- info: 'Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure

-- Gap 2: Shape-independent adaptive dynamic ROM & tightened round bounds
/--
info: @Ix.Cert.MultiStark.fractionLE_projectQueryIndex : ∀ {M h : ℕ},
  h ≤ M →
    ∀ {P : Fin (2 ^ h) → Prop} {ε : ℝ},
      Cryptix.CertiFRI.Oracle.FractionLE P ε →
        Cryptix.CertiFRI.Oracle.FractionLE (fun x => P (Ix.Cert.MultiStark.projectQueryIndex x)) ε
-/
#guard_msgs in #check @Ix.Cert.MultiStark.fractionLE_projectQueryIndex
/--
info: @Ix.Cert.MultiStark.settles_of_depends_on_digests : ∀ {Msg : Type} {Chal : ℕ → Type} {T D : Type}
  [inst : DecidableEq (Cryptix.CertiFRI.Oracle.FSQuery Msg Chal (Cryptix.CertiFRI.Oracle.HashQuery T D))] {Msg₂ : Type}
  (digestsOf : ℕ → Msg → List D) (r : ℕ)
  (interp : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D) → ℕ → Msg → Msg₂),
  (∀ (l₁ l₂ : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D)) (j : ℕ) (m : Msg),
      r ≤ j → interp l₁ j m = interp l₂ j m) →
    (∀ (l₁ l₂ : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D)) (j : ℕ) (m : Msg),
        j < r →
          (∀ root ∈ digestsOf j m,
              ∀ (dims : Array Cryptix.CertiFRI.Dimensions) (index : ℕ) (rows : Array (Array T)),
                Cryptix.CertiFRI.Oracle.Opens l₁ root dims index rows ↔
                  Cryptix.CertiFRI.Oracle.Opens l₂ root dims index rows) →
            interp l₁ j m = interp l₂ j m) →
      Cryptix.CertiFRI.Oracle.Settles interp (Cryptix.CertiFRI.Oracle.Hit digestsOf r)
-/
#guard_msgs in #check @Ix.Cert.MultiStark.settles_of_depends_on_digests
/--
info: @Ix.Cert.MultiStark.soundness_dynamic_rom : ∀ {Msg Msg₂ : Type} {Chal : ℕ → Type} {T D : Type}
  [inst : DecidableEq (Cryptix.CertiFRI.Oracle.FSQuery Msg Chal (Cryptix.CertiFRI.Oracle.HashQuery T D))]
  [inst_1 : (i : ℕ) → Fintype (Chal i)] [∀ (i : ℕ), Nonempty (Chal i)] [inst_3 : Fintype D] [Nonempty D] {α β : Type}
  {r M : ℕ} {digestsOf : ℕ → Msg → List D},
  (∀ (x : Cryptix.CertiFRI.Oracle.FSQuery Msg Chal (Cryptix.CertiFRI.Oracle.HashQuery T D)),
      (Cryptix.CertiFRI.Oracle.chalDigests digestsOf r x).length ≤ M) →
    ∀ {doomed : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg₂ Chal i → Prop}
      {interp : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D) → ℕ → Msg → Msg₂}
      {ε : ℕ → ℝ} {εmax : ℝ},
      Cryptix.CertiFRI.Oracle.RbrSound r doomed ε →
        (∀ i < r, ε i ≤ εmax) →
          0 ≤ εmax →
            doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil →
              Cryptix.CertiFRI.Oracle.Settles interp (Cryptix.CertiFRI.Oracle.Hit digestsOf r) →
                ∀ {adv : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D) α}
                  {Q : ℕ},
                  adv.QueryBound Q →
                    ∀ (msgs : α → ℕ → Msg)
                      {rest :
                        α × Cryptix.CertiFRI.Oracle.Transcript Msg Chal r →
                          Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D) β}
                      {R : ℕ},
                      (∀ (out : α × Cryptix.CertiFRI.Oracle.Transcript Msg Chal r), (rest out).QueryBound R) →
                        ∀
                          {E :
                            β → Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D) → Prop},
                          (∀ (out : α × Cryptix.CertiFRI.Oracle.Transcript Msg Chal r)
                              (l : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.FSAnswer Chal fun x => D))
                              (b : β)
                              (l' : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.Oracle.MerkleAnswer Msg Chal T D)),
                              (Cryptix.CertiFRI.Oracle.fsExperiment r adv msgs).Outcome [] out l →
                                (rest out).Outcome l b l' →
                                  E b l' →
                                    ¬Cryptix.CertiFRI.Oracle.HasBad (Cryptix.CertiFRI.Oracle.Hit digestsOf r) l' →
                                      ¬doomed r (Cryptix.CertiFRI.Oracle.Transcript.mapIdx (interp l') out.2)) →
                            Cryptix.CertiFRI.Oracle.OracleComp.prob E
                                ((Cryptix.CertiFRI.Oracle.fsExperiment r adv msgs).bind rest) [] ≤
                              (↑Q + ↑r + ↑R) * εmax + ↑(max M 3 + 3) * (↑Q + ↑r + ↑R) ^ 2 / (4 * ↑(Fintype.card D))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.soundness_dynamic_rom
/--
info: Ix.Cert.MultiStark.fractionLE_zeta_in_domain_or_shift : ∀ (D : Finset Ix.Cert.MultiStark.K) {g : Ix.Cert.MultiStark.K},
  g ≠ 0 →
    Cryptix.CertiFRI.Oracle.FractionLE (fun ζ => ζ ∈ D ∨ ζ * g ∈ D) (2 * ↑D.card / ↑(Fintype.card Ix.Cert.MultiStark.K))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.fractionLE_zeta_in_domain_or_shift
/--
info: Ix.Cert.MultiStark.fractionLE_zeta_ood : ∀ (D : Finset Ix.Cert.MultiStark.K) {g : Ix.Cert.MultiStark.K},
  g ≠ 0 →
    ∀ {P : Polynomial Ix.Cert.MultiStark.K} {d : ℕ},
      P ≠ 0 →
        P.natDegree ≤ d →
          Cryptix.CertiFRI.Oracle.FractionLE (fun ζ => (ζ ∈ D ∨ ζ * g ∈ D) ∨ Polynomial.eval ζ P = 0)
            (↑(2 * D.card + d) / ↑(Fintype.card Ix.Cert.MultiStark.K))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.fractionLE_zeta_ood
/--
info: @Ix.Cert.MultiStark.fractionLE_logup_beta : ∀ {α : Type u_1} [DecidableEq α] {S : Finset α}
  {fp w : α → Ix.Cert.MultiStark.K} {m₀ : α},
  m₀ ∈ S →
    w m₀ ≠ 0 →
      (∀ m' ∈ S, m' ≠ m₀ → fp m' ≠ fp m₀) →
        Cryptix.CertiFRI.Oracle.FractionLE (fun β => (∀ m ∈ S, β + fp m ≠ 0) ∧ ∑ m ∈ S, w m * (β + fp m)⁻¹ = 0)
          (↑(S.card - 1) / ↑(Fintype.card Ix.Cert.MultiStark.K))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.fractionLE_logup_beta
/--
info: @Ix.Cert.MultiStark.fractionLE_logup_pair : ∀ {α : Type u_1} [DecidableEq α] {S : Finset α}
  {args : α → List Ix.Cert.MultiStark.Fp} {w : α → Ix.Cert.MultiStark.K} {maxArity : ℕ} {m₀ : α},
  m₀ ∈ S →
    w m₀ ≠ 0 →
      (∀ m ∈ S, (args m).length ≤ maxArity) →
        (∀ m' ∈ S,
            m' ≠ m₀ → Ix.Cert.MultiStark.fingerprintPoly (args m') ≠ Ix.Cert.MultiStark.fingerprintPoly (args m₀)) →
          Cryptix.CertiFRI.Oracle.FractionLE
            (fun p =>
              (∀ m ∈ S, p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m) ≠ 0) ∧
                ∑ m ∈ S, w m * (p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m))⁻¹ = 0)
            (↑((S.card - 1) * (maxArity + 1)) / ↑(Fintype.card Ix.Cert.MultiStark.K))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.fractionLE_logup_pair
/-- info: 'Ix.Cert.MultiStark.fractionLE_projectQueryIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_projectQueryIndex
/-- info: 'Ix.Cert.MultiStark.soundness_dynamic_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.soundness_dynamic_rom
/-- info: 'Ix.Cert.MultiStark.fractionLE_zeta_in_domain_or_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_zeta_in_domain_or_shift
/-- info: 'Ix.Cert.MultiStark.fractionLE_zeta_ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_zeta_ood
/-- info: 'Ix.Cert.MultiStark.fractionLE_logup_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_logup_beta
/-- info: 'Ix.Cert.MultiStark.fractionLE_logup_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_logup_pair

-- Gap 3: Unconditional ROM soundness for Plonky3 pruned MMCS
/--
info: @Ix.Cert.MultiStark.soundness_pruned_uniqueDecoding : ∀ {F EF D K : Type} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps EF] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K] [inst_6 : DecidableEq D]
  [inst_7 : Inhabited D] (m : Cryptix.CertiFRI.Exec.FieldModel F EF K) (params : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) (wf : Cryptix.CertiFRI.Exec.WellFormed m params shape)
  [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF] [inst_10 : Fintype K] [inst_11 : Fintype D],
  params.logFinalHeight ≤ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape →
    ∀ {δ : ℝ},
      0 ≤ δ →
        2 * δ + (1 / 2) ^ params.logBlowup ≤ 1 →
          ∀ {εmax : ℝ},
            ↑(Cryptix.CertiFRI.Fri.claimRefs params.logBlowup shape).length *
                    ((1 + δ) * 2 ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape) /
                  ↑(Fintype.card K) ≤
                εmax →
              (1 + δ) * 2 ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape / ↑(Fintype.card K) /
                    2 ^ params.commitPowBits ≤
                  εmax →
                (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax →
                  ∀ {A : Type u_1}
                    {adv : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Exec.OracleAnswer m params shape wf) A}
                    {Q : ℕ},
                    adv.QueryBound Q →
                      ∀ (attempt : A → Ix.Cert.MultiStark.PrunedAttempt F EF D),
                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                            (fun res l =>
                              (∃ f,
                                  (∀
                                      (x :
                                        Cryptix.CertiFRI.Oracle.FSQuery (Cryptix.CertiFRI.Exec.RawMsg F EF D)
                                          (Cryptix.CertiFRI.PcsRbr.GrindChal
                                            (Cryptix.CertiFRI.Exec.powBits params shape)
                                            (Cryptix.CertiFRI.PcsRbr.Chal
                                              (Cryptix.CertiFRI.Exec.modelParams m params shape wf).ldt
                                              (Cryptix.CertiFRI.Exec.modelParams m params shape wf).queries))
                                          (Cryptix.CertiFRI.Oracle.HashQuery K D))
                                      (y : Cryptix.CertiFRI.Exec.OracleAnswer m params shape wf x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Ix.Cert.MultiStark.acceptsPruned m params shape wf f (attempt res.1) = true) ∧
                                Cryptix.CertiFRI.PcsRbr.ClaimsFail
                                  (Cryptix.CertiFRI.Exec.modelParams m params shape wf).ldt
                                  (Cryptix.CertiFRI.Exec.modelParams m params shape wf).shift (1 - δ)
                                  ((Cryptix.CertiFRI.Exec.modelParams m params shape wf).claims
                                    (Cryptix.CertiFRI.Exec.view m params shape
                                      (Cryptix.CertiFRI.Fri.firstMessage (attempt res.1).commitments
                                        (attempt res.1).points (attempt res.1).values))
                                    (Cryptix.CertiFRI.Oracle.committedRow l)))
                            (Ix.Cert.MultiStark.experimentPruned m params shape wf adv attempt) [] ≤
                          (↑Q + (↑(Cryptix.CertiFRI.Exec.modelParams m params shape wf).rounds + 2) +
                                2 * ↑(Cryptix.CertiFRI.Exec.modelParams m params shape wf).verifierQueries) *
                              εmax +
                            ↑(max
                                      ((Cryptix.CertiFRI.Exec.modelParams m params shape wf).batches +
                                        (Cryptix.CertiFRI.Exec.modelParams m params shape wf).rounds)
                                      3 +
                                    3) *
                                (↑Q + (↑(Cryptix.CertiFRI.Exec.modelParams m params shape wf).rounds + 2) +
                                    2 * ↑(Cryptix.CertiFRI.Exec.modelParams m params shape wf).verifierQueries) ^
                                  2 /
                              (4 * ↑(Fintype.card D))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.soundness_pruned_uniqueDecoding
/--
info: Ix.Cert.MultiStark.goldilocks_pruned_fri_soundness : ∀ (params : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) (hlog : Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape ≤ 32),
  params.logFinalHeight ≤ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape →
    ∀ {δ : ℝ},
      0 ≤ δ →
        2 * δ + (1 / 2) ^ params.logBlowup ≤ 1 →
          ∀ {εmax : ℝ},
            ↑(Cryptix.CertiFRI.Fri.claimRefs params.logBlowup shape).length *
                    ((1 + δ) * 2 ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape) /
                  ↑(Fintype.card Ix.Cert.MultiStark.K) ≤
                εmax →
              (1 + δ) * 2 ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape /
                      ↑(Fintype.card Ix.Cert.MultiStark.K) /
                    2 ^ params.commitPowBits ≤
                  εmax →
                (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax →
                  ∀ {D : Type} [inst : DecidableEq D] [inst_1 : Inhabited D] [inst_2 : Fintype D] {A : Type u_1}
                    {adv :
                      Cryptix.CertiFRI.Oracle.OracleComp
                        (Cryptix.CertiFRI.Exec.OracleAnswer Ix.Cert.MultiStark.goldilocksFieldModel params shape ⋯) A}
                    {Q : ℕ},
                    adv.QueryBound Q →
                      ∀
                        (attempt :
                          A →
                            Ix.Cert.MultiStark.PrunedAttempt Cryptix.CertiFRI.P3.Goldilocks
                              Cryptix.CertiFRI.P3.GoldilocksExt3 D),
                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                            (fun res l =>
                              (∃ f,
                                  (∀
                                      (x :
                                        Cryptix.CertiFRI.Oracle.FSQuery
                                          (Cryptix.CertiFRI.Exec.RawMsg Cryptix.CertiFRI.P3.Goldilocks
                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D)
                                          (Cryptix.CertiFRI.PcsRbr.GrindChal
                                            (Cryptix.CertiFRI.Exec.powBits params shape)
                                            (Cryptix.CertiFRI.PcsRbr.Chal
                                              (Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel
                                                  params shape ⋯).ldt
                                              (Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel
                                                  params shape ⋯).queries))
                                          (Cryptix.CertiFRI.Oracle.HashQuery Ix.Cert.MultiStark.K D))
                                      (y :
                                        Cryptix.CertiFRI.Exec.OracleAnswer Ix.Cert.MultiStark.goldilocksFieldModel
                                          params shape ⋯ x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Ix.Cert.MultiStark.acceptsPruned Ix.Cert.MultiStark.goldilocksFieldModel params
                                        shape ⋯ f (attempt res.1) =
                                      true) ∧
                                Cryptix.CertiFRI.PcsRbr.ClaimsFail
                                  (Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                      shape ⋯).ldt
                                  (Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                      shape ⋯).shift
                                  (1 - δ)
                                  ((Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                        shape ⋯).claims
                                    (Cryptix.CertiFRI.Exec.view Ix.Cert.MultiStark.goldilocksFieldModel params shape
                                      (Cryptix.CertiFRI.Fri.firstMessage (attempt res.1).commitments
                                        (attempt res.1).points (attempt res.1).values))
                                    (Cryptix.CertiFRI.Oracle.committedRow l)))
                            (Ix.Cert.MultiStark.experimentPruned Ix.Cert.MultiStark.goldilocksFieldModel params shape ⋯
                              adv attempt)
                            [] ≤
                          (↑Q +
                                  (↑(Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                          shape ⋯).rounds +
                                    2) +
                                2 *
                                  ↑(Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                        shape ⋯).verifierQueries) *
                              εmax +
                            ↑(max
                                      ((Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                            shape ⋯).batches +
                                        (Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel
                                            params shape ⋯).rounds)
                                      3 +
                                    3) *
                                (↑Q +
                                      (↑(Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel
                                              params shape ⋯).rounds +
                                        2) +
                                    2 *
                                      ↑(Cryptix.CertiFRI.Exec.modelParams Ix.Cert.MultiStark.goldilocksFieldModel params
                                            shape ⋯).verifierQueries) ^
                                  2 /
                              (4 * ↑(Fintype.card D))
-/
#guard_msgs in #check @Ix.Cert.MultiStark.goldilocks_pruned_fri_soundness
/--
info: @Ix.Cert.MultiStark.basePoly_of_eval_c1_c2_zero : ∀ {P : Polynomial Ix.Cert.MultiStark.K} {d : ℕ},
  P.degree < ↑(d + 1) →
    ∀ {B : Finset Cryptix.CertiFRI.P3.GoldilocksField},
      d + 1 ≤ B.card →
        (∀ x ∈ B,
            (Polynomial.eval (Cryptix.CertiFRI.P3.Fp3Model.embedHom x) P).c1 = 0 ∧
              (Polynomial.eval (Cryptix.CertiFRI.P3.Fp3Model.embedHom x) P).c2 = 0) →
          Ix.Cert.MultiStark.polyC1 P = 0 ∧
            Ix.Cert.MultiStark.polyC2 P = 0 ∧
              P = Polynomial.map Cryptix.CertiFRI.P3.Fp3Model.embedHom (Ix.Cert.MultiStark.polyC0 P)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.basePoly_of_eval_c1_c2_zero
/-- info: 'Ix.Cert.MultiStark.soundness_pruned_uniqueDecoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.soundness_pruned_uniqueDecoding
/-- info: 'Ix.Cert.MultiStark.goldilocks_pruned_fri_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.goldilocks_pruned_fri_soundness

-- Gap 4a & 4b: Small-height off-domain decoding & AIR selectors / Horner batching
/--
info: @Ix.Cert.MultiStark.decodeMarginOff_blowup2_all_heights : ∀ {F : Type u_1} {D : Finset F} {ℓ : ℕ},
  D.card = 4 * 2 ^ ℓ → Ix.Cert.MultiStark.DecodeMarginOff D (2 ^ ℓ) (1 - 1 / 4)
-/
#guard_msgs in #check @Ix.Cert.MultiStark.decodeMarginOff_blowup2_all_heights
/--
info: @Ix.Cert.MultiStark.eval_decodeOff_of_claimsHoldOff : ∀ {F : Type u_1} [inst : Field F] {D : Finset F} {d : ℕ} {θ : ℝ},
  Ix.Cert.MultiStark.DecodeMarginOff D d θ →
    ∀ {m : ℕ} {claims : Fin m → Cryptix.CertiFRI.Claim F},
      Cryptix.CertiFRI.PcsRbr.ClaimsHoldOff D d θ claims →
        ∀ (k : Fin m),
          (claims k).z ∉ D →
            Polynomial.eval (claims k).z (Ix.Cert.MultiStark.decodeOff D d θ (claims k).f) = (claims k).y ∧
              (Ix.Cert.MultiStark.decodeOff D d θ (claims k).f).degree < ↑(d + 1)
-/
#guard_msgs in #check @Ix.Cert.MultiStark.eval_decodeOff_of_claimsHoldOff
/--
info: Ix.Cert.MultiStark.prob_zeta_in_domain_or_shift_le : ∀ (D : Finset Ix.Cert.MultiStark.K) {g : Ix.Cert.MultiStark.K},
  g ≠ 0 →
    ↑{z | z ∈ D ∨ z * g ∈ D}.card / ↑(Fintype.card Ix.Cert.MultiStark.K) ≤
      2 * ↑D.card / ↑(Fintype.card Ix.Cert.MultiStark.K)
-/
#guard_msgs in #check @Ix.Cert.MultiStark.prob_zeta_in_domain_or_shift_le
/--
info: @Ix.Cert.MultiStark.not_mem_coset_mul_of_mem_subgroup : ∀ {S : Subgroup Ix.Cert.MultiStark.Kˣ}
  {shift : Ix.Cert.MultiStark.Kˣ} {ζ : Ix.Cert.MultiStark.K} {g : Ix.Cert.MultiStark.Kˣ},
  g ∈ S → (∀ s ∈ S, ζ ≠ ↑(shift * s)) → ∀ s ∈ S, ζ * ↑g ≠ ↑(shift * s)
-/
#guard_msgs in #check @Ix.Cert.MultiStark.not_mem_coset_mul_of_mem_subgroup
/--
info: @Ix.Cert.MultiStark.eval_isFirstPoly_on_domain : ∀ {g : Ix.Cert.MultiStark.K} {ℓ : ℕ},
  IsPrimitiveRoot g (2 ^ ℓ) →
    ∀ {i : ℕ}, i < 2 ^ ℓ → Polynomial.eval (g ^ i) (Ix.Cert.MultiStark.isFirstPoly ℓ) = if i = 0 then 2 ^ ℓ else 0
-/
#guard_msgs in #check @Ix.Cert.MultiStark.eval_isFirstPoly_on_domain
/--
info: @Ix.Cert.MultiStark.eval_isLastPoly_on_domain : ∀ {g : Ix.Cert.MultiStark.K} {ℓ : ℕ},
  IsPrimitiveRoot g (2 ^ ℓ) →
    ∀ {i : ℕ},
      i < 2 ^ ℓ → Polynomial.eval (g ^ i) (Ix.Cert.MultiStark.isLastPoly ℓ g) = if i = 2 ^ ℓ - 1 then 2 ^ ℓ * g else 0
-/
#guard_msgs in #check @Ix.Cert.MultiStark.eval_isLastPoly_on_domain
/--
info: @Ix.Cert.MultiStark.card_horner_bad_le : ∀ {cs : List Ix.Cert.MultiStark.K},
  (∃ c ∈ cs, c ≠ 0) → {α | Ix.Cert.MultiStark.hornerFold α cs = 0}.card ≤ cs.length - 1
-/
#guard_msgs in #check @Ix.Cert.MultiStark.card_horner_bad_le
/-- info: 'Ix.Cert.MultiStark.eval_decodeOff_of_claimsHoldOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.eval_decodeOff_of_claimsHoldOff
/-- info: 'Ix.Cert.MultiStark.prob_zeta_in_domain_or_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.prob_zeta_in_domain_or_shift_le
/-- info: 'Ix.Cert.MultiStark.card_horner_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.card_horner_bad_le

-- Gap 5: Linear LogUp soundness, sharded MEMSEG -> WidthROM.Valid, Plan.checkMemo, and IxVM CircuitSound
/--
info: @Ix.Cert.MultiStark.card_logup_beta_bad_le : ∀ {α : Type u_1} [DecidableEq α] {S : Finset α}
  {fp w : α → Ix.Cert.MultiStark.K} {m₀ : α},
  m₀ ∈ S →
    w m₀ ≠ 0 →
      (∀ m' ∈ S, m' ≠ m₀ → fp m' ≠ fp m₀) →
        {β | (∀ m ∈ S, β + fp m ≠ 0) ∧ ∑ m ∈ S, w m * (β + fp m)⁻¹ = 0}.card ≤ S.card - 1
-/
#guard_msgs in #check @Ix.Cert.MultiStark.card_logup_beta_bad_le
/--
info: @Ix.Cert.MultiStark.card_logup_pair_bad_le : ∀ {α : Type u_1} [DecidableEq α] {S : Finset α}
  {args : α → List Ix.Cert.MultiStark.Fp} {w : α → Ix.Cert.MultiStark.K} {maxArity : ℕ} {m₀ : α},
  m₀ ∈ S →
    w m₀ ≠ 0 →
      (∀ m ∈ S, (args m).length ≤ maxArity) →
        (∀ m' ∈ S,
            m' ≠ m₀ → Ix.Cert.MultiStark.fingerprintPoly (args m') ≠ Ix.Cert.MultiStark.fingerprintPoly (args m₀)) →
          {p |
                (∀ m ∈ S, p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m) ≠ 0) ∧
                  ∑ m ∈ S, w m * (p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m))⁻¹ = 0}.card ≤
            (S.card - 1) * (maxArity + 1) * Fintype.card Ix.Cert.MultiStark.K
-/
#guard_msgs in #check @Ix.Cert.MultiStark.card_logup_pair_bad_le
/--
info: @Ix.Cert.MultiStark.memseg_balance_implies_unique : ∀ {ivls : List (ℕ × ℕ)},
  Ix.Cert.MultiStark.DisjointIntervals ivls →
    ∀ {m : Ix.Cert.MultiStark.Fp → ℕ},
      ∑ x, m x + 1 < Cryptix.CertiFRI.P3.Goldilocks.order →
        (∀ (x : Ix.Cert.MultiStark.Fp), ↑(m x) - ↑(m (x - 1)) + Ix.Cert.MultiStark.memsegBoundary ivls x = 0) →
          ∀ (x : Ix.Cert.MultiStark.Fp), m x = Ix.Cert.MultiStark.intervalCover ivls (ZMod.val x) ∧ m x ≤ 1
-/
#guard_msgs in #check @Ix.Cert.MultiStark.memseg_balance_implies_unique
/--
info: @Ix.Cert.MultiStark.plan_checkMemo_of_field_balance : ∀ {source : Aiur.Circuit.System Ix.Cert.MultiStark.Fp}
  {id : String → Except String ℕ} (plan : Aiur.Optimized.Grouping.Plan source id)
  (rom : Aiur.WireROM Ix.Cert.MultiStark.Fp) (root : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)
  (rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp))
  (inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))),
  source.checkContext rom root = Except.ok () →
    List.mapM (plan.inspectRow rom) rows = Except.ok inspected →
      (Aiur.Circuit.Balance.required (fun c => decide (source.MapClaim c)) root
              (Aiur.Optimized.Grouping.activeRules inspected)).length <
          Cryptix.CertiFRI.P3.Goldilocks.order →
        ∀ (provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp),
          (∀
              claim ∈
                Aiur.Circuit.Balance.required (fun c => decide (source.MapClaim c)) root
                  (Aiur.Optimized.Grouping.activeRules inspected),
              (List.map provWeight
                    (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum =
                ↑(List.countP (fun x => decide (x = claim))
                    (Aiur.Circuit.Balance.required (fun c => decide (source.MapClaim c)) root
                      (Aiur.Optimized.Grouping.activeRules inspected)))) →
            ∃ wrows, wrows.length = rows.length ∧ plan.checkMemo rom root wrows = Except.ok ()
-/
#guard_msgs in #check @Ix.Cert.MultiStark.plan_checkMemo_of_field_balance
/--
info: @Ix.Cert.MultiStark.prepared_eval_of_extracted_trace : ∀ {program : Aiur.Modules.Program Ix.Cert.MultiStark.Fp}
  (prepared : Aiur.Modules.Prepared program) (compiled : Aiur.Optimized.ModulesArtifact prepared)
  (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact) {cfg : Aiur.Optimized.Depth.Config},
  Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg →
    cfg.bits ≤ 24 →
      ∀ {id : String → Except String ℕ}
        (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
        plan.WellFormedActivation →
          ∀ {external : String} {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances},
            prepared.find? external = some entry →
              ∀ {rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp} (ivlsOf : ℕ → List (ℕ × ℕ)),
                (∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)) →
                  (∀ (w : ℕ),
                      ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 <
                        Cryptix.CertiFRI.P3.Goldilocks.order) →
                    (∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp),
                        ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length -
                              ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length +
                            Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x =
                          0) →
                      ∀ {args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
                        {result : Aiur.Value Ix.Cert.MultiStark.Fp}
                        {wires : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)}
                        {output : Aiur.WireValue Ix.Cert.MultiStark.Fp},
                        Aiur.Circuit.Erasure.Signed compiled.circuit.system
                            { channel := entry.resolved.name, args := wires, result := output } →
                          ∀ {root : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp},
                            Aiur.Optimized.Depth.erase cfg root =
                                Aiur.Circuit.Erasure.message compiled.circuit.system
                                  { channel := entry.resolved.name, args := wires, result := output } →
                              root.channel ∉ cfg.names →
                                ∀ (rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)),
                                  rows.length ≤ 2 ^ 39 →
                                    ∀
                                      (inspected :
                                        List
                                          (Option
                                            (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))),
                                      (Aiur.Optimized.Depth.system cfg physical.system).checkContext
                                            (Aiur.Circuit.Erasure.rawROM rom) root =
                                          Except.ok () →
                                        List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows =
                                            Except.ok inspected →
                                          (Aiur.Circuit.Balance.required
                                                  (fun c =>
                                                    decide
                                                      ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
                                                  root (Aiur.Optimized.Grouping.activeRules inspected)).length <
                                              Cryptix.CertiFRI.P3.Goldilocks.order →
                                            ∀
                                              (provWeight :
                                                Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) →
                                                  Ix.Cert.MultiStark.Fp),
                                              (∀
                                                  claim ∈
                                                    Aiur.Circuit.Balance.required
                                                      (fun c =>
                                                        decide
                                                          ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim
                                                            c))
                                                      root (Aiur.Optimized.Grouping.activeRules inspected),
                                                  (List.map provWeight
                                                        (List.filter (fun r => decide (r.1 = claim))
                                                          (Aiur.Optimized.Grouping.activeRules inspected))).sum =
                                                    ↑(List.countP (fun x => decide (x = claim))
                                                        (Aiur.Circuit.Balance.required
                                                          (fun c =>
                                                            decide
                                                              ((Aiur.Optimized.Depth.system cfg
                                                                    physical.system).MapClaim
                                                                c))
                                                          root (Aiur.Optimized.Grouping.activeRules inspected)))) →
                                                Aiur.DecodesValues compiled.specialized.program.enums wires
                                                    (Aiur.entryValues args) →
                                                  Aiur.WireValue.decode compiled.specialized.program.enums output =
                                                      some result →
                                                    ∃ value heap,
                                                      prepared.EvalFn external args value heap ∧
                                                        Aiur.Represents
                                                          (Aiur.WireROM.decode compiled.specialized.program.enums
                                                            (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom))
                                                          heap value result
-/
#guard_msgs in #check @Ix.Cert.MultiStark.prepared_eval_of_extracted_trace
/--
info: @Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace : ∀
  {P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → IxVM.Refinement.Digest → Prop},
  IxVM.Refinement.CircuitSound P →
    ∀ {id : String → Except String ℕ}
      {specialized : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]}
      (compiled : Aiur.Optimized.GenericArtifact specialized)
      (physical : Aiur.Optimized.Physical.Prepared compiled.artifact) {cfg : Aiur.Optimized.Depth.Config},
      Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg →
        cfg.bits ≤ 24 →
          ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
            plan.WellFormedActivation →
              ∀ {rom : Aiur.WidthROM IxVM_A.F},
                rom.entries.length ≤ 2 ^ 39 →
                  ∀ (ivlsOf : ℕ → List (ℕ × ℕ)),
                    (∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)) →
                      (∀ (w : ℕ),
                          ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 <
                            Cryptix.CertiFRI.P3.Goldilocks.order) →
                        (∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp),
                            ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length -
                                  ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length +
                                Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x =
                              0) →
                          ∀ (d : IxVM.Refinement.Digest) {wires : List (Aiur.WireValue IxVM_A.F)}
                            {output : Aiur.WireValue IxVM_A.F} {result : Aiur.Value IxVM_A.F},
                            Aiur.Circuit.Erasure.Signed compiled.system
                                { channel := IxVM.Refinement.verifyClaim, args := wires, result := output } →
                              ∀ {root : Aiur.Circuit.Message IxVM_A.F},
                                Aiur.Optimized.Depth.erase cfg root =
                                    Aiur.Circuit.Erasure.message compiled.system
                                      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output } →
                                  root.channel ∉ cfg.names →
                                    ∀ (rows : List (Aiur.Circuit.Row IxVM_A.F)),
                                      rows.length ≤ 2 ^ 39 →
                                        ∀
                                          (inspected :
                                            List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message IxVM_A.F)))),
                                          (Aiur.Optimized.Depth.system cfg physical.system).checkContext
                                                (Aiur.Circuit.Erasure.rawROM rom) root =
                                              Except.ok () →
                                            List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows =
                                                Except.ok inspected →
                                              (Aiur.Circuit.Balance.required
                                                      (fun c =>
                                                        decide
                                                          ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim
                                                            c))
                                                      root (Aiur.Optimized.Grouping.activeRules inspected)).length <
                                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                                ∀
                                                  (provWeight :
                                                    Aiur.Circuit.RuleClaims (Aiur.Circuit.Message IxVM_A.F) →
                                                      Ix.Cert.MultiStark.Fp),
                                                  (∀
                                                      claim ∈
                                                        Aiur.Circuit.Balance.required
                                                          (fun c =>
                                                            decide
                                                              ((Aiur.Optimized.Depth.system cfg
                                                                    physical.system).MapClaim
                                                                c))
                                                          root (Aiur.Optimized.Grouping.activeRules inspected),
                                                      (List.map provWeight
                                                            (List.filter (fun r => decide (r.1 = claim))
                                                              (Aiur.Optimized.Grouping.activeRules inspected))).sum =
                                                        ↑(List.countP (fun x => decide (x = claim))
                                                            (Aiur.Circuit.Balance.required
                                                              (fun c =>
                                                                decide
                                                                  ((Aiur.Optimized.Depth.system cfg
                                                                        physical.system).MapClaim
                                                                    c))
                                                              root (Aiur.Optimized.Grouping.activeRules inspected)))) →
                                                    Aiur.DecodesValues specialized.program.enums wires
                                                        (Aiur.entryValues [IxVM.Refinement.digestValue d]) →
                                                      Aiur.WireValue.decode specialized.program.enums output =
                                                          some result →
                                                        ∃ value heap calls,
                                                          Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world
                                                              IxVM.Refinement.verifyClaim
                                                              [IxVM.Refinement.digestValue d] [] value heap calls ∧
                                                            Aiur.Generic.SourceSemantics.CallsInROM
                                                                (compiled.traceROM rom) calls ∧
                                                              P calls d
-/
#guard_msgs in #check @Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace
/-- info: 'Ix.Cert.MultiStark.card_logup_beta_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.card_logup_beta_bad_le
/-- info: 'Ix.Cert.MultiStark.card_logup_pair_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.card_logup_pair_bad_le
/-- info: 'Ix.Cert.MultiStark.memseg_balance_implies_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.memseg_balance_implies_unique
/-- info: 'Ix.Cert.MultiStark.plan_checkMemo_of_field_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.plan_checkMemo_of_field_balance
/-- info: 'Ix.Cert.MultiStark.prepared_eval_of_extracted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.prepared_eval_of_extracted_trace
/-- info: 'Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace

-- Complete LogUp zero-denominator bound, vectorized ROM, & executable verifier surface
/--
info: @Ix.Cert.MultiStark.card_logup_pair_bad_or_zero_denom_le : ∀ {α : Type u_1} [DecidableEq α] {S S_all : Finset α}
  {args : α → List Ix.Cert.MultiStark.Fp} {w : α → Ix.Cert.MultiStark.K} {maxArity : ℕ} {m₀ : α},
  S ⊆ S_all →
    m₀ ∈ S →
      w m₀ ≠ 0 →
        (∀ m ∈ S, (args m).length ≤ maxArity) →
          (∀ m' ∈ S,
              m' ≠ m₀ → Ix.Cert.MultiStark.fingerprintPoly (args m') ≠ Ix.Cert.MultiStark.fingerprintPoly (args m₀)) →
            {p |
                  (∃ m ∈ S_all, p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m) = 0) ∨
                    ∑ m ∈ S, w m * (p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m))⁻¹ = 0}.card ≤
              ((S.card - 1) * (maxArity + 1) + S_all.card) * Fintype.card Ix.Cert.MultiStark.K
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.card_logup_pair_bad_or_zero_denom_le
/--
info: @Ix.Cert.MultiStark.fractionLE_logup_pair_or_zero_denom : ∀ {α : Type u_1} [DecidableEq α] {S S_all : Finset α}
  {args : α → List Ix.Cert.MultiStark.Fp} {w : α → Ix.Cert.MultiStark.K} {maxArity : ℕ} {m₀ : α},
  S ⊆ S_all →
    m₀ ∈ S →
      w m₀ ≠ 0 →
        (∀ m ∈ S, (args m).length ≤ maxArity) →
          (∀ m' ∈ S,
              m' ≠ m₀ → Ix.Cert.MultiStark.fingerprintPoly (args m') ≠ Ix.Cert.MultiStark.fingerprintPoly (args m₀)) →
            Cryptix.CertiFRI.Oracle.FractionLE
              (fun p =>
                (∃ m ∈ S_all, p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m) = 0) ∨
                  ∑ m ∈ S, w m * (p.1 + Ix.Cert.MultiStark.fingerprintEval p.2 (args m))⁻¹ = 0)
              (↑((S.card - 1) * (maxArity + 1) + S_all.card) / ↑(Fintype.card Ix.Cert.MultiStark.K))
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.fractionLE_logup_pair_or_zero_denom
/--
info: Ix.Cert.MultiStark.vectorized_rom_widthROM_valid : ∀ (rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp)
  (ivlsOf : ℕ → List (ℕ × ℕ)),
  (∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)) →
    (∀ (w : ℕ),
        ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 <
          Cryptix.CertiFRI.P3.Goldilocks.order) →
      (∀ (w : ℕ),
          (∀ (x : Ix.Cert.MultiStark.Fp),
              ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length -
                    ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length +
                  Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x =
                0) ∨
            ∃ K rows,
              1 < K ∧
                (∀ r ∈ rows, Aiur.MultiStarkSpec.KLaneRomRowValid w K r) ∧
                  List.filter (fun e => decide (e.2.length = w)) rom.entries =
                      Aiur.MultiStarkSpec.vecTraceEntries w K rows ∧
                    ∀ (x : Ix.Cert.MultiStark.Fp),
                      (List.map (fun r => Aiur.MultiStarkSpec.vecRowMemsegDelta w K r x) rows).sum +
                          Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x =
                        0) →
        rom.Valid
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.vectorized_rom_widthROM_valid
/-- info: Ix.Cert.MultiStark.checkParams : Ix.Cert.MultiStark.StarkParams → Bool -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.checkParams
/--
info: @Ix.Cert.MultiStark.validatePreamble : (sys : Ix.Cert.MultiStark.StarkSystem) →
  Ix.Cert.MultiStark.BatchProof → optParam ℕ sys.unpinnedMaxLogDegree → Bool
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.validatePreamble
/--
info: @Ix.Cert.MultiStark.verifyBatch : (sys : Ix.Cert.MultiStark.StarkSystem) →
  Ix.Cert.MultiStark.BatchProof → optParam ℕ sys.unpinnedMaxLogDegree → Option (Array (Array Ix.Cert.MultiStark.F))
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatch
/-- info: @Ix.Cert.MultiStark.verifyBatchBytes : ByteArray → ByteArray → ByteArray → optParam (Option ℕ) none → Bool -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatchBytes
/-- info: 'Ix.Cert.MultiStark.card_logup_pair_bad_or_zero_denom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.card_logup_pair_bad_or_zero_denom_le
/-- info: 'Ix.Cert.MultiStark.fractionLE_logup_pair_or_zero_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.fractionLE_logup_pair_or_zero_denom
/-- info: 'Ix.Cert.MultiStark.vectorized_rom_widthROM_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.vectorized_rom_widthROM_valid
/-- info: 'Ix.Cert.MultiStark.validatePreamble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.validatePreamble
/-- info: 'Ix.Cert.MultiStark.verifyBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.verifyBatch
/-- info: 'Ix.Cert.MultiStark.verifyBatchBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.verifyBatchBytes

-- Which verifier `verifyBatchBytes` runs, what acceptance means, the row budgets of a pinned key,
-- and the soundness statements on pinned keys (CertiFRI `e397580`)
/--
info: @Ix.Cert.MultiStark.verifyBatchBytes_of_pinned : ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.params.stage1Pinning = true →
      ∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
        Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? =
          Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatchBytes_of_pinned
/--
info: @Ix.Cert.MultiStark.verifyBatchBytes_of_fromBytes_ok : ∀ {vkBytes : ByteArray} {sys : Ix.Cert.MultiStark.StarkSystem},
  Ix.Cert.MultiStark.StarkSystem.fromBytes vkBytes = Except.ok sys →
    ∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? =
        Ix.Cert.MultiStark.verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg?
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatchBytes_of_fromBytes_ok
/--
info: @Ix.Cert.MultiStark.verifyBatchBytes_eq_true : ∀ {vkBytes claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option ℕ},
  Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
    (∃ sys,
        Ix.Cert.MultiStark.StarkSystem.fromBytes vkBytes = Except.ok sys ∧
          Ix.Cert.MultiStark.verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) ∨
      (∀ (sys : Ix.Cert.MultiStark.StarkSystem), Ix.Cert.MultiStark.StarkSystem.fromBytes vkBytes ≠ Except.ok sys) ∧
        Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatchBytes_eq_true
/--
info: @Ix.Cert.MultiStark.verifyBatchBytesUnpinned_eq_true : ∀ {vkBytes claimsBytes proofBytes : ByteArray}
  {maxLogDeg? : Option ℕ},
  Ix.Cert.MultiStark.verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true →
    ∃ sys batch expected found,
      Ix.Cert.MultiStark.StarkSystem.fromBytes vkBytes = Except.ok sys ∧
        Ix.Cert.MultiStark.decodeClaims claimsBytes = Except.ok expected ∧
          Ix.Cert.MultiStark.BatchProof.fromBytes proofBytes = Except.ok batch ∧
            Ix.Cert.MultiStark.verifyBatch sys batch (maxLogDeg?.getD sys.unpinnedMaxLogDegree) = some found ∧
              (found == expected) = true ∧
                (batch.preamble.headers.size = 1 ∧ Ix.Cert.MultiStark.unpinnedSingleShardRoundsOk sys = true ∨
                  Ix.Cert.MultiStark.udBits128Ok sys.params = true ∧ Ix.Cert.MultiStark.unpinnedRoundsOk sys = true)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.verifyBatchBytesUnpinned_eq_true
/--
info: @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_true : ∀ {vkBytes claimsBytes proofBytes : ByteArray},
  Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true →
    ∃ key,
      Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key ∧
        Ix.Cert.MultiStark.Pinned.keyOk key = true ∧
          Ix.Cert.MultiStark.Pinned.batchPolicyOk key (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes)
                proofBytes =
              true ∧
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinned vkBytes claimsBytes
                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
              true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_true
/--
info: @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_messages : ∀ {vkBytes claimsBytes proofBytes : ByteArray},
  Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true →
    ∃ key pb,
      Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key ∧
        Cryptix.CertiFRI.P3.Wire.decodeBatchPinned proofBytes = some pb ∧
          Cryptix.CertiFRI.P3.Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) =
              some pb.batch.preamble.messages ∧
            Ix.Cert.MultiStark.Pinned.messagesOk key pb.batch.preamble.headers.size pb.batch.preamble.messages = true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_messages
/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  Ix.Cert.MultiStark.Pinned.keyOk key = true →
    Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
        Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
          (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (d : Cryptix.CertiFRI.P3.Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes
                                proofBytes maxLogDeg? =
                              true →
                            (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                Cryptix.CertiFRI.P3.Encoding.keyedDigest
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes
                                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                              true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary key sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field
/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field : ∀ {vkBytes : ByteArray}
  {key : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = true →
            key.toPinnedSystem = some sys →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes proofBytes
                                maxLogDeg? =
                              true →
                            (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes
                                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                              true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey key) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (adv (Cryptix.CertiFRI.P3.Wire.encodeKey key)) fun a =>
                                        Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field

/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  Ix.Cert.MultiStark.Pinned.keyOk key = true →
    Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
        Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
          (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (d : Cryptix.CertiFRI.P3.Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes
                                proofBytes maxLogDeg? =
                              true →
                            (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                Cryptix.CertiFRI.P3.Encoding.keyedDigest
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes
                                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                              true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary key sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight

/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight : ∀ {vkBytes : ByteArray}
  {key : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = true →
            key.toPinnedSystem = some sys →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes proofBytes
                                maxLogDeg? =
                              true →
                            (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes
                                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                              true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey key)
                                                    (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1).2.2).batch.preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (adv (Cryptix.CertiFRI.P3.Wire.encodeKey key)) fun a =>
                                          Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight

/--
info: @Ix.Cert.MultiStark.Pinned.ixVerifyAccepts_spec : ∀ {vkBytes claimsBytes proofBytes : ByteArray},
  Ix.Cert.MultiStark.Pinned.ixVerifyAccepts vkBytes claimsBytes proofBytes = true →
    ∃ key,
      Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key ∧
        Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes = true ∧
          Ix.Cert.MultiStark.Pinned.keyOk key = true ∧
            Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true ∧
              Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true ∧
                key.params.logBlowup = 2 ∧ 128 ≤ key.params.numQueries ∧ key.params.queryPowBits = 20
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.ixVerifyAccepts_spec

/--
info: @Ix.Cert.MultiStark.FixedTables.programKeyCheck_spec : ∀ {keyBytes sourceBytes : ByteArray},
  Ix.Cert.MultiStark.FixedTables.programKeyCheck keyBytes sourceBytes = true →
    ∃ key,
      Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes = some key ∧
        (Ix.Cert.MultiStark.Pinned.noFixedOk key = true ∧
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedNoFixed Cryptix.CertiFRI.Stark.Preset.binary key false
                true =
              true ∨
          Ix.Cert.MultiStark.Pinned.noFixedOk key = false ∧
            ∃ sys src,
              Ix.Cert.MultiStark.FixedTables.Source.ofBytes sourceBytes = some src ∧
                key.toPinnedSystem = some sys ∧
                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                      keyBytes (Ix.Cert.MultiStark.FixedTables.fixedTrace sys src.fixedTables) false true =
                    true)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.FixedTables.programKeyCheck_spec

/--
info: @Ix.Cert.MultiStark.Pinned.ixVerify_hypotheses : ∀ {vkBytes claimsBytes proofBytes sourceBytes : ByteArray},
  Ix.Cert.MultiStark.Pinned.ixVerifyAccepts vkBytes claimsBytes proofBytes = true →
    Ix.Cert.MultiStark.FixedTables.programKeyCheck vkBytes sourceBytes = true →
      ∃ key,
        Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key ∧
          Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes = true ∧
            key.params.stage1Pinning = true ∧
              (Ix.Cert.MultiStark.Pinned.noFixedOk key = true ∧
                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedNoFixed Cryptix.CertiFRI.Stark.Preset.binary key
                      false true =
                    true ∨
                Ix.Cert.MultiStark.Pinned.noFixedOk key = false ∧
                  ∃ sys src,
                    Ix.Cert.MultiStark.FixedTables.Source.ofBytes sourceBytes = some src ∧
                      key.toPinnedSystem = some sys ∧
                        (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                            vkBytes (Ix.Cert.MultiStark.FixedTables.fixedTrace sys src.fixedTables) false true =
                          true)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.ixVerify_hypotheses

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_hypotheses : ∀ {profile : String} {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true →
      ∃ P pre k,
        Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
          Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
            Cryptix.CertiFRI.P3.Wire.decodeKey key = some k ∧
              P.verifyCompactSingleBytes key claims proof = true ∧
                (P.keyChecksOneShardNoFixed pre k true = true ∨
                  ∃ T,
                    Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
                      P.keyChecksOneShardImported pre key T false true = true)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_hypotheses

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_compact_hypotheses : ∀ {profile : String}
  {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true →
      ∃ P pre k sys,
        Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
          Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
            Cryptix.CertiFRI.P3.Wire.decodeKey key = some k ∧
              k.toSystem = some sys ∧
                k.wireOk = true ∧
                  k.check = true ∧
                    P.verifyCompactSingleBytes key claims proof = true ∧
                      pre.friOk P = true ∧
                        P.bounds.shards = 1 ∧
                          sys.admissible = true ∧
                            Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 pre.listBound P.bounds
                                  sys =
                                true ∧
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true ∧
                                (sys.preprocessedIndices.all Option.isNone = true ∨
                                  ∃ T,
                                    Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
                                      Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true ∧
                                        k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T])
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_compact_hypotheses

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_checker : ∀ {profile : String} {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true →
      ∃ P pre T,
        Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
          Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
            Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
              P.verifyCompactZkBytes key claims proof = true ∧ P.zkKeyChecksSingleImported pre key T false true = true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_checker

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_hypotheses : ∀ {profile : String} {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true →
      ∃ P pre T k sys,
        Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
          Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
            Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
              P.verifyCompactZkBytes key claims proof = true ∧
                Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps P pre key k sys T false true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_hypotheses

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_sound : ∀ {profile : String} {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true →
      ∃ P,
        Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
          P.verifyCompactSingleBytes key claims proof = true ∧
            ((∃ T k sys,
                Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
                  Cryptix.CertiFRI.P3.Wire.decodeKey key = some k ∧
                    k.toSystem = some sys ∧ Ix.Cert.MultiStark.OuterCompact.OuterSoundImported P key k sys T) ∨
              ∃ k sys,
                Cryptix.CertiFRI.P3.Wire.decodeKey key = some k ∧
                  k.toSystem = some sys ∧ Ix.Cert.MultiStark.OuterCompact.OuterSoundNoFixed P key k sys)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_sound

/--
info: @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound : ∀ {profile : String} {key claims proof fixed : ByteArray},
  Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true →
    Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true →
      ∃ P T k sys,
        Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
          Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
            P.verifyCompactZkBytes key claims proof = true ∧
              Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k ∧
                k.toSystem = some sys ∧ Ix.Cert.MultiStark.OuterCompact.OuterZkSoundImported P key k sys T
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound

/--
info: @Ix.Cert.MultiStark.Pinned.tableBalanceFp_of_field : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.Pinned.familySystem key = some sys →
    Ix.Cert.MultiStark.Pinned.keyedWeightOk key = true →
      Cryptix.CertiFRI.Stark.Model.messagesUnitOk pre.messages = true →
        Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds pre →
          ∃ w,
            Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds pre w ∧
              ∃ S,
                List.map (fun it => (↑it.1, it.2)) S =
                    Cryptix.CertiFRI.Stark.Model.sendersOf
                      (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                        (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w) ∧
                  (List.map (fun it => it.1.natAbs) S).sum ≤
                      Cryptix.CertiFRI.Exec.Stark.balanceWeight (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys ∧
                    Cryptix.CertiFRI.Stark.Model.TableBalanceBy Cryptix.CertiFRI.Stark.Model.hornerPoly S
                      (Cryptix.CertiFRI.Stark.Model.receiversOf
                        (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                          (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w))
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.tableBalanceFp_of_field
/--
info: @Ix.Cert.MultiStark.Pinned.intBalancedTrim_of_field : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.Pinned.familySystem key = some sys →
    Ix.Cert.MultiStark.Pinned.keyedWeightOk key = true →
      Cryptix.CertiFRI.Stark.Model.messagesUnitOk pre.messages = true →
        Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds pre →
          ∃ w,
            Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds pre w ∧
              ∃ S R,
                List.map (fun it => (↑it.1, it.2)) S =
                    Cryptix.CertiFRI.Stark.Model.sendersOf
                      (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                        (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w) ∧
                  (List.map (fun it => it.1.natAbs) S).sum ≤
                      Cryptix.CertiFRI.Exec.Stark.balanceWeight (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys ∧
                    Cryptix.CertiFRI.Stark.Model.TableBalanceBy Cryptix.CertiFRI.Stark.Model.trimZeros S
                        (Cryptix.CertiFRI.Stark.Model.receiversOf
                          (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                            (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w)) ∧
                      List.map Prod.snd R =
                          List.map (fun t => Cryptix.CertiFRI.Stark.Model.trimZeros t.2)
                            (Cryptix.CertiFRI.Stark.Model.receiversOf
                              (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w)) ∧
                        (∀ (m : List Cryptix.CertiFRI.P3.Fp3Model),
                            ↑(Cryptix.CertiFRI.Stark.Model.netBy id R m) =
                              (List.map Prod.fst
                                  (List.filter (fun t => decide (Cryptix.CertiFRI.Stark.Model.trimZeros t.2 = m))
                                    (Cryptix.CertiFRI.Stark.Model.receiversOf
                                      (Cryptix.CertiFRI.Exec.Stark.batchItemsJT Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                        (Cryptix.CertiFRI.Exec.Stark.keyRecv sys) pre w)))).sum) ∧
                          Cryptix.CertiFRI.Stark.Model.IntBalancedBy id
                              (List.map (fun it => (it.1, Cryptix.CertiFRI.Stark.Model.trimZeros it.2)) S ++ R) ∧
                            Cryptix.CertiFRI.Stark.Model.sentMsgs
                                (List.map (fun it => (it.1, Cryptix.CertiFRI.Stark.Model.trimZeros it.2)) S ++ R) =
                              Cryptix.CertiFRI.Stark.Model.receivedMsgs
                                (List.map (fun it => (it.1, Cryptix.CertiFRI.Stark.Model.trimZeros it.2)) S ++ R)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.intBalancedTrim_of_field
/--
info: def Ix.Cert.MultiStark.Pinned.keyedPlainOk : Cryptix.CertiFRI.P3.Wire.Key → Bool :=
fun k =>
  match Ix.Cert.MultiStark.Pinned.familySystem k with
  | none => false
  | some sys => Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys
-/
#guard_msgs (whitespace := lax) in #print Ix.Cert.MultiStark.Pinned.keyedPlainOk
/--
info: def Ix.Cert.MultiStark.Pinned.keyedWeightOk : Cryptix.CertiFRI.P3.Wire.Key → Bool :=
fun k =>
  match Ix.Cert.MultiStark.Pinned.familySystem k with
  | none => false
  | some sys =>
    Cryptix.CertiFRI.Stark.Model.balanceKeyOk' Cryptix.CertiFRI.P3.Goldilocks.order (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds sys
-/
#guard_msgs (whitespace := lax) in #print Ix.Cert.MultiStark.Pinned.keyedWeightOk
/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  Ix.Cert.MultiStark.Pinned.keyOk key = true →
    Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBalanceOk key = true →
        Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
          (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (d : Cryptix.CertiFRI.P3.Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes
                                proofBytes maxLogDeg? =
                              true →
                            Ix.Cert.MultiStark.Pinned.statementOkBytes
                                  (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d))
                                  claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) =
                                true →
                              (Ix.Cert.MultiStark.Pinned.statementProfile key).verifyBytesPinnedOf
                                  Cryptix.CertiFRI.P3.Encoding.keyedDigest
                                  (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d))
                                  claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.statementProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary key sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed
/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed : ∀ {vkBytes : ByteArray}
  {key : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedBalanceOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = true →
            key.toPinnedSystem = some sys →
              key.params.logBlowup = 2 →
                128 ≤ key.params.numQueries →
                  key.params.queryPowBits = 20 →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                          Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes proofBytes
                                maxLogDeg? =
                              true →
                            Ix.Cert.MultiStark.Pinned.statementOkBytes (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes
                                  (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) =
                                true →
                              (Ix.Cert.MultiStark.Pinned.statementProfile key).verifyBytesPinnedOf
                                  Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes
                                  (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                true) ∧
                        have P := Ix.Cert.MultiStark.Pinned.statementProfile key;
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey key) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (adv (Cryptix.CertiFRI.P3.Wire.encodeKey key)) fun a =>
                                        Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed
/--
info: @Ix.Cert.MultiStark.Pinned.keyOk_cases : ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.noFixedOk key = true ∨
        ∃ d₀,
          key.preprocessedCommit = some #[d₀] ∧
            Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d₀ = key ∧
              (Ix.Cert.MultiStark.Pinned.templateKey key).check = true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.keyOk_cases
/--
info: @Ix.Cert.MultiStark.Pinned.verifyBatchBytes_statementOf : ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.params.stage1Pinning = true →
      ∀ {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option ℕ},
        Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
          Ix.Cert.MultiStark.Pinned.statementOkBytes vkBytes claimsBytes
                (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) =
              true →
            (Ix.Cert.MultiStark.Pinned.statementProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                vkBytes claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
              true
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.verifyBatchBytes_statementOf
/--
info: @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_rowBudget : ∀ {vkBytes claimsBytes proofBytes : ByteArray},
  Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true →
    ∀ {key : Cryptix.CertiFRI.P3.Wire.Key},
      Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
        ∃ sys pb,
          key.toPinnedSystem = some sys ∧
            Cryptix.CertiFRI.P3.Wire.decodeBatchPinned proofBytes = some pb ∧
              pb.batch.preamble.headers.size ≤ Ix.Cert.MultiStark.MAX_BATCH_SHARDS ∧
                (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ sys.maxLogDegree) ∧
                  Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun x => 1) sys pb.batch.preamble ≤
                      Ix.Cert.MultiStark.Pinned.rowsBudget ∧
                    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble ≤
                      Ix.Cert.MultiStark.Pinned.lookupRowsBudget sys (Ix.Cert.MultiStark.Pinned.aiurSizeBounds key)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_rowBudget
/--
info: @Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.Pinned.pinnedBuild key = some sys →
    Ix.Cert.MultiStark.Pinned.keyAdmissionOk key = true →
      ∀ (pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
        Ix.Cert.MultiStark.Pinned.circuitBudgetOk key sys (Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun x => 1) sys pre)
              (Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre) =
            true ↔
          Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun x => 1) sys pre ≤
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.rows ∧
            Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre ≤
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.lookupRows
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget
/--
info: @Ix.Cert.MultiStark.Pinned.le_aiurBoundsOf : ∀ {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {B : Cryptix.CertiFRI.Stark.BatchBounds},
  B.shards = Ix.Cert.MultiStark.MAX_BATCH_SHARDS ∧
      B.claims = Ix.Cert.MultiStark.Pinned.MAX_SHARD_CLAIMS ∧
        B.messages = 2 * Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS ∧
          B.len = max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) →
    Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 B sys = true →
      B.rows ≤ (Ix.Cert.MultiStark.Pinned.aiurBoundsOf k sys).rows ∧
        B.lookupRows ≤ (Ix.Cert.MultiStark.Pinned.aiurBoundsOf k sys).lookupRows
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.le_aiurBoundsOf
/--
info: @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_v6_569 : ∀ {vkBytes : ByteArray}
  {key : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      key.params.logBlowup = 2 →
        128 ≤ key.params.numQueries →
          key.params.queryPowBits = 20 →
            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
              ∃ sys,
                key.toPinnedSystem = some sys ∧
                  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                            vkBytes claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                          true) ∧
                    have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have c := P.bounds.shards + 11;
                    have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q : ℕ),
                          adv.QueryBound Q →
                            6 *
                                  (c * (Q + N) +
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
                                2 ^ 128 →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
                                        ∀
                                          (l' :
                                            Cryptix.CertiFRI.Oracle.Log
                                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                slots 64))
                                          (f :
                                            (x :
                                                Cryptix.CertiFRI.Oracle.SpongeQuery
                                                  (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                  Cryptix.CertiFRI.P3.Digest
                                                  (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest)) →
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                slots 64 x),
                                          Cryptix.CertiFRI.Exec.Stark.BatchViolatesPinnedJ s₀
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (569 / 1024) l' f
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                      Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(c * (Q + N) +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                      2 ^ 128 +
                                    ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_v6_569

-- Verifying-key decoder parity & executable LookupsPlain soundness
/-- info: Ix.Cert.MultiStark.checkLookupsPlain : Ix.Cert.MultiStark.SysCircuit → Bool -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.checkLookupsPlain
/-- info: Ix.Cert.MultiStark.computeVkDigest : Array Ix.Cert.MultiStark.SysCircuit → Ix.Cert.MultiStark.D -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.computeVkDigest
/-- info: Ix.Cert.MultiStark.checkSystem : Ix.Cert.MultiStark.StarkSystem → Bool -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.checkSystem
/-- info: @Ix.Cert.MultiStark.checkLookupsPlain_sound : ∀ {c : Ix.Cert.MultiStark.SysCircuit}, Ix.Cert.MultiStark.checkLookupsPlain c = true → c.LookupsPlain -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.MultiStark.checkLookupsPlain_sound
/-- info: 'Ix.Cert.MultiStark.computeVkDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.computeVkDigest
/-- info: 'Ix.Cert.MultiStark.checkLookupsPlain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.checkLookupsPlain_sound
/-- info: 'Ix.Cert.MultiStark.lookup_eval_congr_of_checkLookupsPlain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.lookup_eval_congr_of_checkLookupsPlain
/-- info: 'Ix.Cert.MultiStark.respectsBlowupBudget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.respectsBlowupBudget_iff
/-- info: 'Ix.Cert.MultiStark.StarkSystem.fromBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.StarkSystem.fromBytes_sound
/-- info: 'Ix.Cert.MultiStark.checkSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.checkSystem_sound
/-- info: 'Ix.Cert.MultiStark.decodeClaims_ok_implies_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.decodeClaims_ok_implies_wire

example {bytes : ByteArray} {sys : Ix.Cert.MultiStark.StarkSystem}
    (h : Ix.Cert.MultiStark.StarkSystem.fromBytes bytes = .ok sys) :
    sys.vkDigest = Ix.Cert.MultiStark.computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ Ix.Cert.MultiStark.checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup :=
  Ix.Cert.MultiStark.StarkSystem.fromBytes_sound h

example {sys : Ix.Cert.MultiStark.StarkSystem}
    (h : Ix.Cert.MultiStark.checkSystem sys = true) :
    sys.vkDigest = Ix.Cert.MultiStark.computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ Ix.Cert.MultiStark.checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup :=
  Ix.Cert.MultiStark.checkSystem_sound h

example {c : Ix.Cert.MultiStark.SysCircuit}
    (htopo : Ix.Cert.MultiStark.checkTopological c.nodes = true)
    (hlp : Ix.Cert.MultiStark.checkLookupsPlain c = true)
    {prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁ s2Cur₂ s2Next₂ publics₂ : Array Ix.Cert.MultiStark.EF}
    {isFirst₁ isLast₁ isTrans₁ isFirst₂ isLast₂ isTrans₂ : Ix.Cert.MultiStark.EF}
    {vals₁ vals₂ : Array Ix.Cert.MultiStark.EF}
    (h1 : Ix.Cert.MultiStark.sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
      isFirst₁ isLast₁ isTrans₁ = some vals₁)
    (h2 : Ix.Cert.MultiStark.sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
      isFirst₂ isLast₂ isTrans₂ = some vals₂) :
    ∀ l ∈ c.lookups,
      vals₁[l.multiplicity]? = vals₂[l.multiplicity]? ∧
      ∀ a ∈ l.args, vals₁[a]? = vals₂[a]? :=
  Ix.Cert.MultiStark.lookup_eval_congr_of_checkLookupsPlain htopo hlp h1 h2

-- Compiled EP1 transparent balanced verifier & Route D 124-bit soundness (`OuterCompiledSound`)
/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_eq
/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_frame_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_frame_accepts
/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight_ep1
/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1

-- Additional `OuterCompiledSound`, strict `rejectInactivePreprocessed`, and `OuterTiling2Sound` axiom fences
-- (NOTE: `#print axioms` only — no new `#check` commands so `StatementClosureManifest` remains intact)
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_strict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_strict_sound
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_bits_124
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_eq
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_sound_tight_ep1
/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict_sound_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_bits_124
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify_bits_124
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_bits_124
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompact
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerify
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124
/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1
/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_evalFn_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_evalFn_of_single

-- Pinned-VK `--stark-zk` OuterZkSound & hiding `OuterTiling2Sound` axiom fences
-- (NOTE: `#print axioms` only — no new `#check` commands so `StatementClosureManifest` remains intact)
/-- info: 'Ix.Cert.MultiStark.OuterCompact.zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123_7
/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerZkAccept_facts_with_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerZkAccept_facts_with_fixedActive
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7
/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123
