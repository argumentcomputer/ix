import Ix.Cert.Security.GuardedField

/-! # Integer counts for the degree-guarded batch verifier

Grouped circuits may pad a call with zeroes. We retain the full field
statement and count messages after deleting trailing zeroes, using the same
stage-one witness. No fixed channel arity is required. -/

namespace Ix.Cert.Security

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteLinkPinned
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23

/-- The smaller lookup-row budget follows from the shape guard, even with
the extra public claims allowed in the full profile. -/
theorem guarded_lookupRows_le {k : Wire.Key} (hkey : keyOk k = true)
    (hsh : keyIxVmC2p23ShapeOkB k = true) :
    (ixVmC2p23Bounds k).lookupRows ≤ (aiurProfile k).bounds.lookupRows := by
  obtain ⟨_, _, s, hs, hb, _⟩ := keyOk_checks hkey
  have shape := keyIxVmC2p23ShapeOkB_implies_shape hkey hs hsh
  have hlen : Stark.Admissible.lenBound s (aiurSizeBounds k) ≤ 256 := shape.hlen
  have hpos := three_le_lenBound k s
  have hlo : (ixVmC2p23Bounds k).lookupRows + fixedItems (aiurSizeBounds k) ≤
      itemsBudget s (aiurSizeBounds k) := by
    unfold itemsBudget
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hlen)).trans (by
      dsimp only [ixVmC2p23Bounds, fixedItems, aiurSizeBounds]
      decide)
  simp only [aiurProfile, aiurBounds, hb]
  exact Nat.le_sub_of_add_le hlo

/-- Transfer the key-only weight check used by the pinned profile audit.
The channel check and the statement check play no role in this transfer. -/
theorem guarded_balance_of_keyedWeight {k : Wire.Key} {sys : System Goldilocks Digest}
    (hkey : keyOk k = true) (hsh : keyIxVmC2p23ShapeOkB k = true)
    (hfam : familySystem k = some sys) (hw : keyedWeightOk k = true) :
    balanceKeyOk' Goldilocks.order (ixVmC2p23Bounds k) sys = true := by
  have h := keyedWeightOk_spec hfam hw
  simp only [balanceKeyOk', decide_eq_true_eq] at h ⊢
  refine lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add ?_
    (Nat.mul_le_mul_right (keyWeight sys) (guarded_lookupRows_le hkey hsh))) ?_) h
  all_goals
    obtain ⟨_, _, s, _, hb, _⟩ := keyOk_checks hkey
    simp only [aiurProfile, aiurBounds, hb, aiurBoundsOf, aiurSizeBounds, ixVmC2p23Bounds]
    decide

/-- The maximum allowed sender weight for this guarded profile. -/
theorem guarded_balance_iff {k : Wire.Key} {sys : System Goldilocks Digest} :
    balanceKeyOk' Goldilocks.order (ixVmC2p23Bounds k) sys = true ↔
      keyWeight sys ≤ 32768 := by
  simp only [balanceKeyOk', decide_eq_true_eq]
  let weight (n : ℕ) := 4096 + 562949953286144 * n + 131072
  have hm : Monotone weight :=
    fun _ _ h => Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h)) le_rfl
  change weight (keyWeight sys) < Goldilocks.order ↔ _
  constructor
  · intro h
    by_contra! bad
    exact h.not_ge (le_trans (show Goldilocks.order ≤ weight 32769 by decide)
      (hm (Nat.succ_le_of_lt bad)))
  · exact fun h => (hm h).trans_lt (show weight 32768 < Goldilocks.order by decide)

/-- The exact check performed by `Scripts/CheckPinnedProfile.lean` already
implies the guarded sender cap on the family system. -/
theorem guarded_weight_le_of_keyedWeight {k : Wire.Key} {sys : System Goldilocks Digest}
    (hkey : keyOk k = true) (hfix : noFixedOk k = false)
    (hsh : keyIxVmC2p23ShapeOkB k = true)
    (hks : (templateKey k).toPinnedSystem = some sys) (hw : keyedWeightOk k = true) :
    keyWeight sys ≤ 32768 :=
  (guarded_balance_iff (k := k)).mp
    (guarded_balance_of_keyedWeight hkey hsh (familySystem_of_fixed hfix hks) hw)

/-- The integer lifts and the stage-one tables refer to the very same
selection. Equality is asserted for the multisets of trimmed messages. -/
def GuardedTrimmedStatement (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∃ w t, FieldWitnessPlain starkModel sys T B pre w ∧
    StageOneTables starkModel sys T Goldilocks.toZMod pre w t ∧
      ∃ S R : List (ℤ × List Fp3Model),
        S.map (fun it => ((it.1 : Fp3Model), it.2)) =
          sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w) ∧
        (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
        TableBalanceBy trimZeros S
          (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)) ∧
        R.map Prod.snd = (receiversOf (batchItemsJT starkModel sys (keyRecv sys)
          pre w)).map (fun t => trimZeros t.2) ∧
        (∀ m, ((netBy id R m : ℤ) : Fp3Model) = (((receiversOf (batchItemsJT
          starkModel sys (keyRecv sys) pre w)).filter
            fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
        IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
        sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
          receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R)

theorem guardedTrimmed_of_field {k : Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {pre : BatchPreamble Goldilocks Digest}
    (hw : keyWeight sys ≤ 32768) (hu : messagesUnitOk pre.messages = true)
    (h : BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod
      (ixVmC2p23Bounds k) pre) :
    GuardedTrimmedStatement sys T (ixVmC2p23Bounds k) pre := by
  let _ : CharP Fp3Model Goldilocks.order := Cryptix.CertiFRI.P3.Exec.charP_fp3Model
  obtain ⟨w, t, field, tables⟩ := h
  exact ⟨w, t, field, tables, field.intBalancedTrim (guarded_balance_iff.mpr hw) hu⟩

/-- The degree-guarded byte-ROM guarantee extends to trimmed integer counts
at the same error. The key-side sender cap is static. The runtime message
policy supplies unit multiplicities for every accepted batch. -/
theorem guardedTrimmed_soundness_133 {vk : ByteArray} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk₀ : Wire.decodeKey vk = some k₀) (hkey : keyOk k₀ = true)
    (hfix : noFixedOk k₀ = false) (hsh : keyIxVmC2p23ShapeOkB k₀ = true)
    (hks : (templateKey k₀).toPinnedSystem = some sys)
    (hw : keyWeight sys ≤ 32768) (hT : fixedTraceOk sys T = true) (s₀ : Digest) :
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
              ¬ GuardedTrimmedStatement sys T P.bounds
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
  obtain ⟨verifyM, hv, hbound⟩ := guardedField_soundness_133 hk₀ hkey hfix hsh hks hT s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l h => ?_) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, hG, hacc⟩, hpol, hbad⟩ := h
  refine ⟨⟨G, hG, hacc⟩, fun hfield => hbad (guardedTrimmed_of_field hw ?_ hfield)⟩
  obtain ⟨_, _, _, _, _, _, pb, _, _, _, _, hm, hb, _, _, _, hmsg, _⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc.1
  simp only [pinnedBatchOf, hb, Option.getD_some]
  rw [hmsg]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  exact messagesUnitOk_of_messagesOk hpol.1.1

/-- info: 'Ix.Cert.Security.guarded_balance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guarded_balance_iff

/-- info: 'Ix.Cert.Security.guarded_weight_le_of_keyedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guarded_weight_le_of_keyedWeight

/-- info: 'Ix.Cert.Security.guardedTrimmed_soundness_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedTrimmed_soundness_133

end Ix.Cert.Security
