import Ix.Cert.ProgramBridge.Accepted
import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.MultiStark.PinnedSoundness

/-! # Guarded field soundness of the inner verifier (IX-20)

The full Aiur profile cannot use CertiFRI's integer-balance theorem at 133 bits.
The optional shape gate checks a smaller row budget. Here we use that budget
and recover the field statement consumed by Ix, with no channel-tag check.

The ideal and byte reductions adapt CertiFRI's
`GoldilocksExt3JohnsonPinned133` (Apache-2.0 / MIT), replacing the final
integer lifting step by the field-plain-base argument of `SecurityAudit`.
-/

namespace Ix.Cert.Security

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.Qrom
open Ix.Cert.MultiStark.BatchLogDeg23

/-- The shipped key profile cannot discharge either the statement check or
the 133-bit pinning inequality required by the integer theorem. -/
theorem aiurProfile_excludes_integer_133 {key : Wire.Key}
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true) :
    let P := Ix.Cert.MultiStark.Pinned.aiurProfile key
    P.statementChecks = false ∧
      ¬ (4 * 2 ^ 133 * (21 * P.bounds.rows) ≤ 3 * Goldilocks.order ^ 3) := by
  obtain ⟨_, _, sys, _, hb, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  refine ⟨rfl, ?_⟩
  simp only [Ix.Cert.MultiStark.Pinned.aiurProfile, Ix.Cert.MultiStark.Pinned.aiurBounds, hb]
  exact negControl_release05_fullCap_rowsBudget_exceeds_qrom64

/-- The ideal experiment charges squeeze queries for rounds and all queries for collisions.
The fixed-key family can have maximum log degree 30. -/
private theorem pinnedFixed_field_133 {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            BatchLogDegLE 23 (attempt out.1).2 ∧
            ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hmainW := Admissible.mainWidthOk_sound hmainOk
  have := fp3Model_charP
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < (553 / 1024 : ℝ) := by rw [hbl]; norm_num
  have hθ : (1 : ℝ) < (553 / 1024 : ℝ) * 2 ^ sys.fri.logBlowup := by rw [hbl]; norm_num
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have hkeyed := keyedFamily_sdoomedPinnedFamH (fslots := fslots) (slots := slots) (width := width)
    sys (553 / 1024) B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFamH sys (553 / 1024) B.toBounds N))
      (r := pinnedSpongeMaxSteps B.toBounds 32) (by positivity)
      (hstep_doomedAll hkeyed (by positivity) fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL
          (M := starkModel) (sys := sys.withFixedCommit d)
          (V := maxLogDegVariant (sys.withFixedCommit d) B.toBounds N 23)
          (θ := 553 / 1024) (B := B.toBounds)
          (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
          (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
          (by positivity) (by norm_num) (by norm_num)
          (show (1 / 2 : ℝ) ^ sys.fri.logBlowup < (553 / 1024 : ℝ) ^ 2 by rw [hbl]; norm_num)
          hL7 hfslots
          (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hqn hqpow hfslots hslots hwidth
            hcommit hquery) hlen m hd).mono_right
          (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
            (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hdeg23, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats starkModel sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats starkModel sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ starkModel sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats starkModel sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hgood' : GoodLogSponge
      (sdoomedPinnedL starkModel sys' (maxLogDegVariant sys' B.toBounds N 23) (553 / 1024)
        B.toBounds (pinPcsBinH sys' 25 26 (553 / 1024))) s₀
      (pinnedSpongeMaxSteps B.toBounds 32) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hj := verifyBatchPinnedPrunedSpongeJ_good_maxLogDeg s₀ sys' (553 / 1024) B.toBounds hbl
    hpreH hk (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    (Fp3Model.natCast_inj_le hNp) hmainW hθρ (by norm_num) hgood' hf pa hcomp hacc hcov hdeg23
  refine hj fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble :=
    ⟨w,
     ⟨fun q hq i => Polynomial.natDegree_le_iff_degree_le.mpr
        (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i)),
      fun q hq hfix i hi => by
        obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
        exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
          (heights_of_accepts hacc hhdr) hθ hp hfix (hpairs q hq).1 i hi,
      ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
      senderBound_of_not_circCFail hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
        (fun q hq => (hpairs q hq).2),
      hbal⟩,
     fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdr q.2.2 hp
  exact hFB.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT hheights (fun q hq => Nat.le_trans (Nat.le_add_right _ _) (htwo q hq))

open Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.Encoding

/-- The oracle-dependent part is the unmodified Aiur profile. The two extra
checks are the executable shard/row and degree guards on the same proof bytes. -/
def guardedFieldAccepts (key : Wire.Key) (G : DomainSep.KeyedInput → Digest)
    (vk claims messages proof : ByteArray) : Prop :=
  (aiurProfile key).verifyBytesPinnedOf G vk claims messages proof = true ∧
  batchIxVmC2p23RowBudgetOkB vk proof = true ∧ batchLogDegLeB 23 proof = true

/-- Connect the runtime wrapper to the bad event of the byte reduction. -/
theorem guardedFieldAccepts_of_verify {vk claims messages proof : ByteArray} {key : Wire.Key}
    (hk : Wire.decodeKey vk = some key)
    (h : verifyBatchBytesPinnedWithLogDeg23 vk claims messages proof = true) :
    keyOk key = true ∧ keyIxVmC2p23ShapeOkB key = true ∧
      batchPolicyOk key messages proof = true ∧
      guardedFieldAccepts key keyedDigest vk claims messages proof := by
  simp only [verifyBatchBytesPinnedWithLogDeg23, verifyBatchBytesPinnedWithLogDegCap,
    batchKeyIxVmC2p23ShapeOkB, hk, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hbud⟩, ⟨_, hd⟩, hver⟩ := h
  obtain ⟨key', hk', hkey, hpol, hacc⟩ := verifyBatchBytesPinnedWith_eq_true hver
  rw [hk] at hk'
  cases hk'
  exact ⟨hkey, hsh, hpol, by rwa [Profile.verifyBytesPinnedOf_keyedDigest], hbud, hd⟩

/-- Restrict the simulation bounds without changing the verifier or transcript. -/
private theorem guardedFieldAccepts_fixed {key : Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {G : DomainSep.KeyedInput → Digest}
    {claims messages proof : ByteArray} {d : Digest}
    (hb : ∃ s, pinnedBuild key = some s)
    (hdec : ∀ r, Wire.decodeKey (Wire.encodeKey (keyWith key r)) = some (keyWith key r))
    (hsys : ∀ r, (keyWith key r).toPinnedSystem = some (sys.withFixedCommit r))
    (hroot : Merkle.root (ByteOracle.baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    (h : guardedFieldAccepts key G (Wire.encodeKey (keyWith key d)) claims messages proof) :
    fixedCheckOf { aiurProfile key with bounds := ixVmC2p23Bounds key } key sys T G
      (d, pinnedBatchOf proof) = true ∧ BatchLogDegLE 23 (pinnedBatchOf proof) := by
  obtain ⟨hacc, hbud, hd⟩ := h
  obtain ⟨s, hb⟩ := hb
  obtain ⟨hchk, _⟩ := fixedCheckOf_of_verifyBytesPinnedOf (aiurProfile key) key sys T
    hdec hsys hroot hacc
  obtain ⟨pb, hpb, hdeg, _⟩ := batchLogDegLeB_spec hd
  simp only [batchIxVmC2p23RowBudgetOkB, hdec, hpb, hsys, pinnedBatchShardsLeB,
    Bool.and_eq_true] at hbud
  simp only [pinnedBatchOf, hpb, Option.getD_some, fixedCheckOf, Profile.pinnedBatchCheckOf,
    Profile.pinnedPreambleChecks, Profile.preambleChecks, Admissible.batchCoveredOk,
    Admissible.preambleCoveredOk, Bool.and_eq_true, aiurProfile, aiurBounds, hb] at hchk ⊢
  obtain ⟨hr, ⟨⟨⟨⟨⟨_, hclaims⟩, hm⟩, hlen⟩, hrest⟩, _⟩, hv⟩ := hchk
  exact ⟨⟨hr, ⟨⟨⟨⟨⟨hbud.1.1, hclaims⟩, hm⟩, hlen⟩, hrest⟩, hbud.2⟩, hv⟩, hdeg⟩

/-- For every fixed-trace key passing the executable shape gate, the guarded
inner verifier has a field-plain-base byte ROM reduction with 133-bit round
term. The collision and hybrid terms are separate. The profile update below
only sizes the simulation. The event still uses the original Aiur profile. -/
theorem guardedField_soundness_133 {vk : ByteArray} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk₀ : Wire.decodeKey vk = some k₀) (hkey : keyOk k₀ = true)
    (hfix : noFixedOk k₀ = false) (hsh : keyIxVmC2p23ShapeOkB k₀ = true)
    (hks : (templateKey k₀).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true) (s₀ : Digest) :
    let P := { aiurProfile k₀ with bounds := ixVmC2p23Bounds k₀ }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts k₀ G (Wire.encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro P N NT SQ c
  obtain ⟨_, hfloor, s, hsys₀, hb, _⟩ := keyOk_checks hkey
  obtain ⟨d₀, _, heq, hck⟩ := (keyOk_cases hk₀ hkey).resolve_left (by simp [hfix])
  have hw : k₀.WireOk := by
    simp only [keyOk, Bool.and_eq_true] at hkey
    exact Wire.Key.wireOk_spec hkey.1.2
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith hw hck
  have hsys := VerifyBytesPinnedKeyed.keyWith_toPinnedSystem (k₀ := k₀) hks
  have h₀ := hsys d₀
  rw [heq, hsys₀] at h₀
  cases h₀
  have hshape := keyIxVmC2p23ShapeOkB_implies_shape hkey hsys₀ hsh
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  have hplainC := keyOk_constraintsPlainOk hb hkey
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, _, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys₀
  have hma : P.multiArity = false := aiurProfile_multiArity (key := k₀) hfloor
  have hNp := hshape.hNp
  have hpinOk5 := pinningOk_5_of_133 P.bounds sys hC hZ hβ hγ hpin hNp
  obtain ⟨-, -, -, -, -, hN, -⟩ := Admissible.pinningOk_sound hpinOk5
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationSq (fslots := 32)
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hadm hpinOk5 hmainOk le_rfl le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := ByteLinkPinnedFixed.queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Wire.PinnedBatch :=
    fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)
  let E : Digest × Wire.PinnedBatch → Prop := fun a =>
    BatchLogDegLE 23 a.2 ∧
    ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds a.2.batch.preamble
  have hred : ∀ out l,
      Outcome (ByteLink.byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        guardedFieldAccepts k₀ G (Wire.encodeKey (keyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hdeg⟩ := guardedFieldAccepts_fixed ⟨_, hb⟩ hdec hsys hroot hacc
    rw [ByteLink.byteExperiment_accepts hv _ _ hout G hG]
    exact ⟨hchk, hdeg, hbad⟩
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact ByteLinkHybrid.outcome_bind_pure_fst h₃
  have hmain := ByteLinkHybrid.prob_byteExperiment_le_hybridLoss S hv hfaith
    (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) hadvK attempt E
    (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [ByteLinkPinnedFixed.fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨ByteLinkPinned.batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal := pinnedFixed_field_133 s₀ sys T P.bounds hbl hqn hqpow hadm
    hmainOk hplainC hT hpreH hk hC hZ hβ hγ hpin hN hNp le_rfl le_rfl (hcpow.trans (by decide))
    (by change sys.fri.queryPowBits = 20 at hqpow; omega) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) attempt).bind
      cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) attempt) attempt :=
    VerifyBytesPinnedKeyed.bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => hred out l hout hE).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hdeg23, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hdeg23, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos zero_lt_two _)]
    linarith

open Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping Aiur.MultiStarkSpec

/-- The same byte-ROM bound for the actual integer memo check of any linked
program. Ix's message and row policy and the guarded lookup-row budget suffice.
No integer balance of the raw variable-length LogUp messages is asserted. -/
theorem guardedMemo_soundness_133 {vk : ByteArray} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {source : Aiur.Generic.Source Fp} {entry : String} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry k₀ sys T idx argsOf wordsOf)
    (hk₀ : Wire.decodeKey vk = some k₀) (hkey : keyOk k₀ = true)
    (hfix : noFixedOk k₀ = false) (hsh : keyIxVmC2p23ShapeOkB k₀ = true)
    (hks : (templateKey k₀).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true) (s₀ : Digest) :
    let P := { aiurProfile k₀ with bounds := ixVmC2p23Bounds k₀ }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts k₀ G (Wire.encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2) ∧
              batchPolicyOk k₀ (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ∃ p, ClaimsForOf idx (wordsOf p) (output out.1.2).1 ∧
                ¬ ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
                  rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
                  L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok ())
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro P N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := guardedField_soundness_133 hk₀ hkey hfix hsh hks hT s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l h => ?_) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, hG, hacc⟩, hpol, p, hclaim, hbad⟩ := h
  refine ⟨⟨G, hG, hacc⟩, fun hfield => hbad ?_⟩
  obtain ⟨d₀, _, heq, hck⟩ := (keyOk_cases hk₀ hkey).resolve_left (by simp [hfix])
  have hw : k₀.WireOk := by
    simp only [keyOk, Bool.and_eq_true] at hkey
    exact Wire.Key.wireOk_spec hkey.1.2
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith hw hck
  have hsys := VerifyBytesPinnedKeyed.keyWith_toPinnedSystem (k₀ := k₀) hks
  have h₀ := hsys d₀
  rw [heq] at h₀
  obtain ⟨hfixed, _⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound
    (keyOk_to_innerV6_checked hkey h₀).2.2.2.2.1
  obtain ⟨ha, hbud, _⟩ := hacc
  have heights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdec hsys ha
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed ha
  have hclaims := batchClaimsFp_of_acceptedOf (o := output out.1.2) ha hclaim
  refine memoFacts_of_fieldPlainBase L hfield ?_ ?_ heights htwo ?_ hclaims
  all_goals
    obtain ⟨_, _, _, _, _, _, pb, _, _, _, _, hm, hb, _, _, _, hmsg, _⟩ :=
      Profile.verifyBytesPinnedOf_accepts ha
    simp only [pinnedBatchOf, hb, Option.getD_some]
  · simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
    rw [hmsg]
    exact hpol.1.1
  · simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
    exact hpol.1.2
  · simp only [batchIxVmC2p23RowBudgetOkB, hdec, hsys, hb, Bool.and_eq_true] at hbud
    have hl := (Admissible.rowBudgetOk_spec hbud.2).2.2
    exact lt_of_le_of_lt (Nat.add_le_add_right hl 1)
      (show (ixVmC2p23Bounds k₀).lookupRows + 1 < 2 ^ 63 by
        dsimp only [ixVmC2p23Bounds]
        decide)

/-- info: 'Ix.Cert.Security.aiurProfile_excludes_integer_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.aiurProfile_excludes_integer_133

/-- info: 'Ix.Cert.Security.guardedFieldAccepts_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedFieldAccepts_of_verify

/-- info: 'Ix.Cert.Security.guardedField_soundness_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedField_soundness_133

/-- info: 'Ix.Cert.Security.guardedMemo_soundness_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedMemo_soundness_133

end Ix.Cert.Security
