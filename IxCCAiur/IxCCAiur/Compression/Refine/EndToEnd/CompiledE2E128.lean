import IxCCAiur.CompiledSpecializedAggr
import IxCCAiur.Compression.AggrRangeEntrySound
import IxCCAiur.Compression.AggrWrapEntrySound
import IxCCAiur.Compression.Refine.AggrTreePinned
import IxCCAiur.Compression.Refine.EndToEnd.CompiledPcd
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBits

/-!
# End-to-End 123–124-Bit Composition for Compiled Recursive Verifier & Compiled Aggregator

Composes the IxCC-compiled recursive verifier and compiled aggregator pipelines at concrete
123–124-bit non-ZK classical STARK security in the experiment work `T` (paired with
`Refine.EndToEnd.CompiledIxVM128` for the certified compiled IxVM single-run and two-run bounds,
kept in a sibling module to avoid the `IxCK`/`IxVMRefinement` kernel namespace diamond):

1. **Compiled Recursive Verifier (`compiled_recursive_to_pinnedWeak_bits_124`,
   `inner_weak_verifier_knowledge_bits_124`):**
   - Outer compiled recursive verifier: bad acceptance probability `≤ T / 2^124` for
     yielding witness streams accepted by `VerifierEntries.verifyRecursive` (and hence
     CertiFRI's `Pinned.verifyBatchBytesPinnedWeak = true` under admissible inner keys/claims),
     plus fixed-budget corollaries at `T ≤ 2^60` and `T ≤ 2^80`.
   - Inner weak verifier: concrete 124-bit straight-line simultaneous knowledge extraction
     for `Pinned.aiurProfile k₀` (`≤ T / 2^124`), plus fixed-budget corollaries.

2. **Compiled Aggregator (`compiled_aggr_pcd_tight_depth_bits_123`,
   `compiled_aggr_pcd_depth_concrete_kappa_123`, `compiled_aggr_e2e_tree_and_pcd_bits_123`,
   `compiled_specialized_rangeLeaf_src_sound`, `compiled_specialized_wrapIxvm_src_sound`,
   `compiled_specialized_wrapAggregate_src_sound`):**
   - Separated depth-`d` PCD headline: proved two-key ROM root bound `≤ T / 2^123` (for
     abstract adversary class `Class`) plus explicit recursive heuristic budget
     `∑ k : Fin d, κ k Q`.
   - Concrete-`κ` depth-`d` corollary: under `∀ k : Fin d, κ k Q ≤ T / 2^124`, total
     failure probability `≤ (1 + d) * (T / 2^123)` (and `≤ (1 + d) / 2^63` at `T ≤ 2^60`,
     `≤ (1 + d) / 2^43` at `T ≤ 2^80`).
   - Full composition with `AggrTreePinned.verifyAggregateRoot_to_acceptedAggrTree` (all 19
     shapes `0..18`, concrete `PinnedAcceptedAggrTree` and `AggrDerivation19`) and the
     specialized range-leaf / wrap source-to-Lean entry soundness theorems.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledE2E128

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Cryptix.CertiFRI.P3.PinnedBits
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open IxCC.AiurBackend
open IxCC.AiurBackend.CompiledVerifierIngress
open IxCC.AiurBackend.CompiledPackageBinding
open IxCC.AiurBackend.CompiledEndToEnd
open IxCC.AiurBackend.CompiledSourceLink
open IxCC.AiurBackend.CompiledSpecializedAggr
open IxCC.AiurBackend.CertifiedPassChain
open Refine.EndToEnd.CompiledPcd

/-! ## Shared Arithmetic & Key-Check Discharges -/

/-- Every `Pinned.aiurProfile k` has shard bound `MAX_BATCH_SHARDS = 2^16`. -/
theorem aiurProfile_shards_le (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile Pinned.aiurBounds
  cases Pinned.pinnedBuild k <;>
    simp [Pinned.aiurBoundsOf, Pinned.aiurSizeBounds, MAX_BATCH_SHARDS]

/-- Extracting `k.wireOk = true` from `Pinned.keyOk k = true`. -/
theorem wireOk_of_pinnedKeyOk {k : Key} (hk : Pinned.keyOk k = true) : k.wireOk = true := by
  unfold Pinned.keyOk at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.1.2

/-- Fixed-budget specialization at `T ≤ 2^60` for a 124-bit bound (`1 / 2^64`). -/
theorem budget_60_of_bits_124 {p T : ℝ} (hp : p ≤ T / 2 ^ 124) (hT : T ≤ 2 ^ 60) :
    p ≤ 1 / (2 : ℝ) ^ 64 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 60) (lam := 124) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^80` for a 124-bit bound (`1 / 2^44`). -/
theorem budget_80_of_bits_124 {p T : ℝ} (hp : p ≤ T / 2 ^ 124) (hT : T ≤ 2 ^ 80) :
    p ≤ 1 / (2 : ℝ) ^ 44 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 80) (lam := 124) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^60` for a 123-bit bound (`1 / 2^63`). -/
theorem budget_60_of_bits_123 {p T : ℝ} (hp : p ≤ T / 2 ^ 123) (hT : T ≤ 2 ^ 60) :
    p ≤ 1 / (2 : ℝ) ^ 63 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 60) (lam := 123) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^80` for a 123-bit bound (`1 / 2^43`). -/
theorem budget_80_of_bits_123 {p T : ℝ} (hp : p ≤ T / 2 ^ 123) (hT : T ≤ 2 ^ 80) :
    p ≤ 1 / (2 : ℝ) ^ 43 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 80) (lam := 123) (by omega) hT)

/-- Fixed-budget specialization for a depth-`d` PCD bound `(1 + d) * (T / 2^123)`. -/
theorem depth_budget_of_bits_123 {p T : ℝ} {d k : ℕ}
    (hp : p ≤ (1 + (d : ℝ)) * (T / 2 ^ 123)) (hk : k ≤ 123) (hT : T ≤ 2 ^ k) :
    p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ (123 - k) := by
  have h1 := div_two_pow_le_of_le (lam := 123) hk hT
  have hd : (0 : ℝ) ≤ 1 + (d : ℝ) := by positivity
  calc p ≤ (1 + (d : ℝ)) * (T / 2 ^ 123) := hp
    _ ≤ (1 + (d : ℝ)) * (1 / (2 : ℝ) ^ (123 - k)) := mul_le_mul_of_nonneg_left h1 hd
    _ = (1 + (d : ℝ)) / (2 : ℝ) ^ (123 - k) := by ring

/-- When `p ≤ 1`, `p ≤ e₁ + e₂ + K`, and `0 ≤ e₁, e₂, K`, we may cap each root error at `1`. -/
theorem cap_two_root_errors {p e₁ e₂ K : ℝ}
    (hp1 : p ≤ 1) (hp : p ≤ e₁ + e₂ + K) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hK : 0 ≤ K) :
    p ≤ min 1 e₁ + min 1 e₂ + K := by
  by_cases h1 : 1 ≤ e₁
  · have hmin1 : min 1 e₁ = 1 := min_eq_left h1
    have hmin2 : 0 ≤ min 1 e₂ := le_min (by norm_num) he₂
    linarith
  · by_cases h2 : 1 ≤ e₂
    · have hmin2 : min 1 e₂ = 1 := min_eq_left h2
      have hmin1 : 0 ≤ min 1 e₁ := le_min (by norm_num) he₁
      linarith
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      exact hp

private theorem simBound_nonneg (NT SQ Qc Wc : ℕ) :
    0 ≤ Cryptix.CertiFRI.P3.TightBound.simBound NT SQ Qc Wc := by
  unfold Cryptix.CertiFRI.P3.TightBound.simBound Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost
  have hq : (0 : ℝ) ≤ (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) := by
    have : (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) = (Qc : ℝ) ^ 2 := by ring
    rw [this]; positivity
  positivity

/-! ## Section 1: Compiled Recursive Verifier (124-Bit Outer & Inner Weak Verifier) -/

/-- Discharges `NativeBound key sys T entryIdx post` into a concrete 124-bit work bound
`≤ T / 2^124` (with `T ≤ 2^60 → 1 / 2^64` and `T ≤ 2^80 → 1 / 2^44`) whenever
`keyChecksPinnedImported` holds on `(key, vkBytes, T)`. -/
theorem nativeBound_to_bits_124 {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {post : Digest8 → Digest8 → Prop}
    (hdec : decodeKey vkBytes = some key)
    (hsys : key.toPinnedSystem = some sys)
    (himp : (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true)
    (hnb : NativeBound key sys T entryIdx post) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun out log =>
              Ix.Cert.IxVMBridge.AcceptedIn key log out.1.1 (output out.1.2) ∧
              ∃ a b, ClaimsForOf entryIdx (tupleWords (digestPair a b)) (output out.1.2).1 ∧
                ¬ post a b)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨k', sys', hdec', hsys', hw, -, hT, -, -⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec himp
  have hkEq : k' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hsEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
  subst sys'
  have hS : (aiurProfile key).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le key
  have hN := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_toPinnedSystem hw hsys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys T) hS
  obtain ⟨verifyM, hv, hbound⟩ := hnb
  refine ⟨verifyM, hv, fun A adv Q W hQ hW output => ?_⟩
  have h124 := prob_le_of_min_le (hbound A adv Q W hQ hW output)
    (tightBound_bits_124 _ _ _ _ Q W hS hN hSQ)
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

/-- Extract `keyChecksPinnedImported` from `checkCompiledPackagePin`. -/
private theorem keyChecksPinnedImported_of_packagePin
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id} {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : IxCC.Ixon.Address}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
      false true = true := by
  have hfacts := checkCompiledPackagePin_spec hpin
  obtain ⟨hprogKey, key', hdec', -⟩ := ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
  · rw [hfixed] at hnf; cases hnf
  · have hsEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
    subst sys'
    have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
      Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
    subst hsrcEq
    exact himp

/-- **Compiled Recursive Verifier 124-Bit End-to-End Soundness (`verifyRecursive` → `verifyBatchBytesPinnedWeak`):**
Composes `compiled_recursive_package_native_bound` with `tightBound_bits_124` and
`WireBridge.verifyBatchBytesPinnedWeak_of_verifyRecursive`: except with probability
`≤ T / 2^124` (and `≤ 1 / 2^64` at `T ≤ 2^60`, `≤ 1 / 2^44` at `T ≤ 2^80`), any accepted
outer proof claiming `(a, b)` yields inner witness streams `(kb, cb, pb)` accepted by
`VerifierEntries.verifyRecursive`, which implies CertiFRI's weak pinned verifier
`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak` accepts whenever the inner key
and claims satisfy the single-claim / key-pin checks. -/
theorem compiled_recursive_to_pinnedWeak_bits_124 {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    (hsat : RecursiveRootSat c.levels.src c.sourceId c.ctors)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source
      "MultiStark::verify_multi_stark_proof" id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : IxCC.Ixon.Address}
    (hb : buildExportedOf c.linked.prepared.environment.source
      "MultiStark::verify_multi_stark_proof" groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution
      ["MultiStark::verify_multi_stark_proof"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun out log =>
              Ix.Cert.IxVMBridge.AcceptedIn key log out.1.1 (output out.1.2) ∧
              ∃ a b, ClaimsForOf entryIdx (tupleWords (digestPair a b)) (output out.1.2).1 ∧
                ¬ ∃ (kb cb pb : ByteArray),
                    VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
                      (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
                      (WireBridge.ofBytes pb.data.toList) = 1 ∧
                    ∀ {kIn : Key},
                      WireBridge.claimsAtMostOneOk
                        (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
                        (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val = 1 →
                      decodeKey kb = some kIn →
                      Pinned.keyOk kIn = true →
                      Pinned.keyHasUnsegmentedRom kIn = false →
                      WireBridge.keyRowWeightsMirrorOk kIn = true →
                      FixedTables.programKeyBoundsOk kb = true →
                      Pinned.verifyBatchBytesPinnedWeak kb cb pb = true ∧
                        Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure kb) =
                          WireBridge.digest8OfWords (digest32OfDigest8 a) ∧
                        Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb) =
                          WireBridge.digest8OfWords (digest32OfDigest8 b))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  have himp := keyChecksPinnedImported_of_packagePin hsys hdec hfixed hpin
  have hnb := compiled_package_consumer_bound hb hex hk hsys hdec hfixed hroot hpin
    (fun a b =>
      ∃ (kb cb pb : ByteArray),
        VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
          (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1 ∧
        ∀ {kIn : Key},
          WireBridge.claimsAtMostOneOk
            (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
            (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val = 1 →
          decodeKey kb = some kIn →
          Pinned.keyOk kIn = true →
          Pinned.keyHasUnsegmentedRom kIn = false →
          WireBridge.keyRowWeightsMirrorOk kIn = true →
          FixedTables.programKeyBoundsOk kb = true →
          Pinned.verifyBatchBytesPinnedWeak kb cb pb = true ∧
            Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure kb) =
              WireBridge.digest8OfWords (digest32OfDigest8 a) ∧
            Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb) =
              WireBridge.digest8OfWords (digest32OfDigest8 b))
    (fun {a b _} ev => by
      obtain ⟨kb, cb, pb, hk32, hc32, hp32, hrec⟩ :=
        compiled_recursive_eval_sound_len c hNoFuel covered hsat ev
      have hrec' :
          VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
            (WireBridge.ofBytes (ByteArray.mk kb.toArray).data.toList)
            (WireBridge.ofBytes (ByteArray.mk cb.toArray).data.toList)
            (WireBridge.ofBytes (ByteArray.mk pb.toArray).data.toList) = 1 := by
        simpa using hrec
      have hfit : VerifierEntries.streamsFit
          (WireBridge.ofBytes (ByteArray.mk kb.toArray).data.toList)
          (WireBridge.ofBytes (ByteArray.mk cb.toArray).data.toList)
          (WireBridge.ofBytes (ByteArray.mk pb.toArray).data.toList) = true := by
        simp only [VerifierEntries.streamsFit, Bool.and_eq_true]
        exact ⟨⟨WireBridge.streamFits_ofBytes_of_lt (by simpa using lt_trans hk32 (by decide)),
                WireBridge.streamFits_ofBytes_of_lt (by simpa using lt_trans hc32 (by decide))⟩,
               WireBridge.streamFits_ofBytes_of_lt (by simpa using lt_trans hp32 (by decide))⟩
      refine ⟨⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨pb.toArray⟩, hrec',
        fun hone hdecIn hkeyIn hunsegIn hwtIn hboundsIn => ?_⟩
      have hw := WireBridge.verifyBatchBytesPinnedWeak_of_verifyRecursive hrec' hfit hone hdecIn
        hkeyIn hunsegIn hwtIn hboundsIn
      exact ⟨hw.1, hw.2.2.2.1, hw.2.2.2.2⟩)
  exact nativeBound_to_bits_124 hdec hsys himp hnb

/-- **Inner Weak Verifier 124-Bit Simultaneous Knowledge Extraction (`Pinned.aiurProfile k₀`):**
Instantiates CertiFRI's 124-bit weak pinned simultaneous knowledge soundness corollary at
`P := aiurProfile k₀` (discharging `P.bounds.shards ≤ 2^16` unconditionally), bounding
invalid weak-accepted logs by `((NS + Q) + ND + W) / 2^124` (with `2^-64` at `2^60` and
`2^-44` at `2^80`). -/
theorem inner_weak_verifier_knowledge_bits_124
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : (aiurProfile k₀).multiArity = false)
    (hbl : (aiurProfile k₀).fri.logBlowup = 2)
    (hqn : 128 ≤ (aiurProfile k₀).fri.numQueries)
    (hqpow : (aiurProfile k₀).fri.queryPowBits = 20)
    (hcpow : (aiurProfile k₀).fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile k₀).bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let P := aiurProfile k₀
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier
        (Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        let work : ℝ := (((NS + Q) + ND + W : ℕ) : ℝ)
        let p := prob (fun _ l =>
            Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
              (fun l d pb =>
                Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                  k₀ sys T P.bounds (569 / 1024) l d pb) l) E []
        p ≤ work / 2 ^ 124 ∧
        (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
        (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124
      hw hck hks hT (aiurProfile_shards_le k₀) hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  refine ⟨verifyM, hv, fun A E NS ND Q W hlo hhi hQ hW => ?_⟩
  have h124 := hb A E NS ND Q W hlo hhi hQ hW
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

/-! ## Section 3: Compiled Aggregator (123-Bit Two-Key PCD Root + 19-Shape Tree + Explicit `κ`) -/

/-- Exact arithmetic discharge for `twoKeyTightErr`: on any two imported pinned Aiur keys
`(kA, sysA, TA)` and `(kV, sysV, TV)` with `R := twoKeyRecSystem ...` and
`NS := fixedRootQueries sysA' TA + fixedRootQueries sysV' TV`, each key's capped tight error
is at most `((NS + Q) + R.verifier.queries + W b) / 2^124`, so their sum is at most
`((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2^123`. -/
theorem twoKeyTightErr_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) :
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
    let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
    min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W true) +
      min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W false) ≤
      work / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA : (aiurProfile kA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kA
  have hSV : (aiurProfile kV).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kV
  have hNTA : fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV : fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA : (sysA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV : (sysV.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  set R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
    hvA hvV children calls
  set NTA := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA
  set NTV := fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
  set NA := ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
    (aiurProfile kA).bounds.shards
  set NV := ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
    (aiurProfile kV).bounds.shards
  set NS := NTA + NTV
  set ND := R.verifier.queries
  have hND_eq : ND = max (NTA + NA) (NTV + NV) := by
    change Finset.univ.sup (fun b : Bool =>
      (twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV b).queries) = _
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [twoKeyVerifiers, fixedNodeVerifier, nodeQueries, NTA, NTV, NA, NV]
    rfl
  have hNA_le : NA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NA = ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV_le : NV ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NV = ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  have hB : NS + ND ≤ 2 ^ 48 := by
    rw [hND_eq]
    omega
  have hSQA : (aiurProfile kA).bounds.shards *
      shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds NTA hSA
    have hle : NTA + (NTA + NA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQV : (aiurProfile kV).bounds.shards *
      shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds NTV hSV
    have hle : NTV + (NTV + NV) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hA124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kA).bounds.shards NTA
      ((aiurProfile kA).bounds.shards *
        shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32)
      NS ND Q (W true) hSA hB (by omega) hSQA
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W true ≤ (NS + Q) + ND + max (W true) (W false))
  have hV124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kV).bounds.shards NTV
      ((aiurProfile kV).bounds.shards *
        shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32)
      NS ND Q (W false) hSV hB (by omega) hSQV
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W false ≤ (NS + Q) + ND + max (W true) (W false))
  exact add_div_two_pow_124_le_123 hA124 hV124

/-- **Compiled Aggregator 123-Bit Depth-`d` PCD Headline (Separated Proved ROM Root + Explicit `κ`):**
Composes `compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind` with
`twoKeyTightErr_bits_123`: for any compiled aggregator `(sourceA, entryA)` satisfying
`CompiledAggrEntrySound sourceA entryA` and any non-negative recursive extraction budget `κ`,
the proved two-key ROM root bound is concretely `≤ T / 2^123` (zero remaining arithmetic
hypotheses), separated cleanly from `∑ k : Fin d, κ k Q`. -/
theorem compiled_aggr_pcd_tight_depth_bits_123
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hver, hstep, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind
      hdecA hchkA hsA linkA unitA hEntryA hdecV hchkV hsV L s₀
  refine ⟨hver, hstep, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  dsimp only [R, NS, work] at hK ⊢
  obtain ⟨Valid, ch, hV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  rw [Fintype.sum_bool] at hprob
  have hcap := cap_two_root_errors (prob_le_one _ _ _) hprob
    (simBound_nonneg _ _ _ _) (simBound_nonneg _ _ _ _)
    (Finset.sum_nonneg fun k _ => hκ0 k Q)
  have h123 := twoKeyTightErr_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls Q W
  linarith

/-- **Concrete-`κ` Depth-`d` Corollary (`≤ (1 + d) · T / 2^123` + Fixed-Budget Specializations):**
Under `∀ k : Fin d, κ k Q ≤ T / 2^124`, the depth-`d` compiled aggregator failure probability
is at most `(1 + d) * (T / 2^123)` (with `≤ (1 + d) / 2^63` at `T ≤ 2^60` and
`≤ (1 + d) / 2^43` at `T ≤ 2^80`). -/
theorem compiled_aggr_pcd_depth_concrete_kappa_123 {p work : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q : ℕ}
    (hp : p ≤ work / 2 ^ 123 + ∑ k : Fin d, κ k Q)
    (hκ : ∀ k : Fin d, κ k Q ≤ work / 2 ^ 124)
    (hwork : 0 ≤ work) :
    p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
    (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
    (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hκ' : ∀ k : Fin d, κ k Q ≤ work / 2 ^ 123 := fun k =>
    (hκ k).trans (by
      have : work / (2 : ℝ) ^ 124 ≤ work / 2 ^ 123 := by
        have h2 : (0 : ℝ) ≤ work := hwork
        nlinarith
      exact this)
  have hbud := compiled_pcd_depth_budget_le hp hκ'
  have htot : p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) := by linarith
  exact ⟨htot,
    fun h60 => by simpa using depth_budget_of_bits_123 htot (k := 60) (by omega) h60,
    fun h80 => by simpa using depth_budget_of_bits_123 htot (k := 80) (by omega) h80⟩

/-- **Unified Compiled Aggregator Composition (Shared-Variable 19-Shape Tree + 123-Bit Depth-`d` PCD):**
Couples the compiled two-key 123-bit depth-`d` PCD theorem (`compiled_aggr_pcd_tight_depth_bits_123`,
with `ChildKnowledgeAfter` and `κ` explicitly named as the recursion assumption) directly to the
19-shape pinned aggregation tree derivation (`AggregateSpec.acceptedAggrTree_of_stepAndSubtrees`)
on the **exact same** `(a, b, w, t, ctx)` variables:
1. Every accepted compiled aggregator batch `CheckedBatch kA sysA TA idxA a b bytes` extracts a
   `CompiledAggrStepWitness sourceA entryA a b w` whose recursive completion `t` (`t.rootStep = w`,
   `SubtreesAccepted`, `AllTreeChildrenPinnedAdmissible` — automatic for `.step0 w` on base steps)
   yields `AggregateRootAccepted`, `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds`
   at `ctx.stmtOfDigest (digest32OfDigest8 b)`.
2. Inside the depth-`d` 123-bit PCD run (`prob ≤ work / 2^123 + ∑ k : Fin d, κ k Q`), every valid
   aggregation node `n` (`Valid l n ∧ IsAggrNode kA kV n`) extracts `(a, b, w)` satisfying
   `CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n)` and directly
   bridges that same `(a, b, w)` to `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds`. -/
theorem compiled_aggr_e2e_tree_and_pcd_bits_123
    -- 1. Shared 19-shape semantic domain
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    -- 2. Compiled aggregator + IxVM two-key PCD inputs
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hver, hstep, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_aggr_pcd_tight_depth_bits_123
      hdecA hchkA hsA linkA unitA hEntryA hdecV hchkV hsV L s₀
  have hbridge : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w →
      ∀ {tbl : List ByteArray}
        (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
        (t : AggregatePure.AggrTreeWitness),
        t.rootStep = w →
        AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
        AggregateSpec.AggrTreeCovered tbl t →
        AggregateSpec.AllTreeChildrenPinnedAdmissible t →
        AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
        Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
        _root_.Aggr.AggrDerivation19 sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
        _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) := by
    intro a b w hw tbl ctx t hrootEq hsub hcov hadm
    obtain ⟨_, _, _, _, _, hacc⟩ := hw
    rw [← hrootEq] at hacc
    exact AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm
  refine ⟨hver, fun batch => ?_, vA, hvA, vV, hvV, ?_⟩
  · obtain ⟨w, hw⟩ := hstep batch
    exact ⟨w, hw, hbridge hw⟩
  · intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
    obtain ⟨Valid, ch, hV, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
    refine ⟨Valid, ch, hV, ?_, hG, hVm, hprob⟩
    intro l n hval hAggr
    have hNotVm : ¬ IsVmNode kA kV n := by
      intro hVmN
      unfold IsAggrNode at hAggr
      unfold IsVmNode at hVmN
      rw [hAggr] at hVmN
      cases hVmN
    rcases hV l n hval hNotVm with ⟨_, a, b, w, hw, hexec⟩ | ⟨hNotA, _⟩
    · exact ⟨a, b, w, hw, hexec, hbridge hw⟩
    · exact False.elim (hNotA hAggr)

/-- **Canonical-Decoder Full E2E Corollary (`compiled_aggr_e2e_canonical_bits_123`):**
Instantiates ALL THREE conjuncts of `compiled_aggr_e2e_tree_and_pcd_bits_123` (verifier
acceptance, shared-variable batch → 19-shape tree derivation, AND the full 123-bit depth-`d`
PCD probability bound `work / 2^123 + ∑ k : Fin d, κ k Q`) with the computable lossless
witness-local decoders `AggregateSpec.canonicalAggrDecodersOn tbl` and ZERO global BLAKE3
injectivity hypothesis: for any finite preimage table `tbl` covering `t`, either `tbl` witnesses
a concrete `Address.blake3Pure` collision/zero-preimage (`Blake3CollisionWitness tbl`), or the
full 19-shape `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds` hold at
`(canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)`. -/
theorem compiled_aggr_e2e_canonical_bits_123
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hver, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_aggr_e2e_tree_and_pcd_bits_123 (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hdecV hchkV hsV L s₀
  refine ⟨hver, ?_, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol
  · intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
    obtain ⟨Valid, ch, hV, hAggrBr, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
    refine ⟨Valid, ch, hV, ?_, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol

/-- **Specialized Entry Source-to-Step Soundness (`verifyRangeLeaf` & `verifyWrap*`):**
Connects `CompiledSpecializedAggr` source runs directly to `AggregateStepAccepted` (shape 10)
and `verifyAggregateStep` (shapes 0/1) via `AggrRangeEntrySound` and `AggrWrapEntrySound`. -/
theorem compiled_specialized_rangeLeaf_src_sound {front : IxCC.Recheck.FrontFir} {cid : IxCC.Src.CId}
    {ctors : RecursiveFirInput.SourceCtors}
    (hsat : RangeLeafRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint vk output preamble shards : List UInt8}
    (ha : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value a) ns)
    (hb : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value b) nc)
    (hsrc :
      let args := [RecursiveFirInput.srcDigest ctors ns, RecursiveFirInput.srcDigest ctors nc,
        RecursiveFirInput.srcBytes ctors allowed, RecursiveFirInput.srcBytes ctors hint,
        RecursiveFirInput.srcBytes ctors vk, RecursiveFirInput.srcBytes ctors output,
        RecursiveFirInput.srcBytes ctors preamble, RecursiveFirInput.srcBytes ctors shards]
      ((∃ k' v, IxCC.Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', IxCC.Src.run front.src k' cid args = .stuck))
    (hfit : VerifierEntries.streamsFit (WireBridge.ofBytes vk) (WireBridge.ofBytes preamble)
      (WireBridge.ofBytes shards) = true) :
    VerifierEntries.verifyAggregation (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrStreamEntry.rangeWitness (WireBridge.ofBytes allowed) (WireBridge.ofBytes vk)
        (WireBridge.ofBytes output) (WireBridge.ofBytes preamble) (WireBridge.ofBytes shards)) = 1 ∧
    AggregateSpec.AggregateStepAccepted (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrStreamEntry.rangeWitness (WireBridge.ofBytes allowed) (WireBridge.ofBytes vk)
        (WireBridge.ofBytes output) (WireBridge.ofBytes preamble) (WireBridge.ofBytes shards)) := by
  have h1 := verifyRangeLeaf_eq_one_of_src_run hsat ha hb hsrc
  exact ⟨AggrStreamEntry.verifyRangeLeaf_full h1 hfit, (AggrStreamEntry.verifyRangeLeaf_sound h1).2⟩

theorem compiled_specialized_wrapIxvm_src_sound {front : IxCC.Recheck.FrontFir} {cid : IxCC.Src.CId}
    {ctors : RecursiveFirInput.SourceCtors}
    (hsat : WrapIxvmRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key claims proof : List UInt8}
    (ha : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value a) ns)
    (hb : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value b) nc)
    (hsrc :
      let args := [RecursiveFirInput.srcDigest ctors ns, RecursiveFirInput.srcDigest ctors nc,
        RecursiveFirInput.srcBytes ctors allowed, RecursiveFirInput.srcBytes ctors hint,
        RecursiveFirInput.srcBytes ctors key, RecursiveFirInput.srcBytes ctors claims,
        RecursiveFirInput.srcBytes ctors proof]
      ((∃ k' v, IxCC.Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', IxCC.Src.run front.src k' cid args = .stuck))
    (hfit : VerifierEntries.streamsFit (WireBridge.ofBytes key) (WireBridge.ofBytes claims)
      (WireBridge.ofBytes proof) = true) :
    VerifierEntries.verifyAggregation (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrWrapEntry.childWitness 0 (WireBridge.ofBytes allowed) (WireBridge.ofBytes key)
        (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)) = 1 ∧
    AggregateSpec.AggregateStepAccepted (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrWrapEntry.childWitness 0 (WireBridge.ofBytes allowed) (WireBridge.ofBytes key)
        (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)) := by
  have h1 := verifyWrapIxvm_eq_one_of_src_run hsat ha hb hsrc
  have hs := AggrWrapEntry.verifyWrap_sound (kind := 0) h1 hfit
  exact ⟨hs.2.1, hs.2.2⟩

theorem compiled_specialized_wrapAggregate_src_sound {front : IxCC.Recheck.FrontFir} {cid : IxCC.Src.CId}
    {ctors : RecursiveFirInput.SourceCtors}
    (hsat : WrapAggregateRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key claims proof : List UInt8}
    (ha : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value a) ns)
    (hb : RecursiveFirInput.PublicWords (F := CompiledSourceLink.F) (IxVM.Refinement.digest8Value b) nc)
    (hsrc :
      let args := [RecursiveFirInput.srcDigest ctors ns, RecursiveFirInput.srcDigest ctors nc,
        RecursiveFirInput.srcBytes ctors allowed, RecursiveFirInput.srcBytes ctors hint,
        RecursiveFirInput.srcBytes ctors key, RecursiveFirInput.srcBytes ctors claims,
        RecursiveFirInput.srcBytes ctors proof]
      ((∃ k' v, IxCC.Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', IxCC.Src.run front.src k' cid args = .stuck))
    (hfit : VerifierEntries.streamsFit (WireBridge.ofBytes key) (WireBridge.ofBytes claims)
      (WireBridge.ofBytes proof) = true) :
    VerifierEntries.verifyAggregation (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrWrapEntry.childWitness 1 (WireBridge.ofBytes allowed) (WireBridge.ofBytes key)
        (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)) = 1 ∧
    AggregateSpec.AggregateStepAccepted (digest32OfDigest8 a) (digest32OfDigest8 b)
      (AggrWrapEntry.childWitness 1 (WireBridge.ofBytes allowed) (WireBridge.ofBytes key)
        (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)) := by
  have h1 := verifyWrapAggregate_eq_one_of_src_run hsat ha hb hsrc
  have hs := AggrWrapEntry.verifyWrap_sound (kind := 1) h1 hfit
  exact ⟨hs.2.1, hs.2.2⟩

/-! ## Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_recursive_to_pinnedWeak_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_recursive_to_pinnedWeak_bits_124

/-- info: 'Refine.EndToEnd.CompiledE2E128.inner_weak_verifier_knowledge_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_weak_verifier_knowledge_bits_124

/-- info: 'Refine.EndToEnd.CompiledE2E128.twoKeyTightErr_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_bits_123

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_aggr_pcd_tight_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_aggr_pcd_tight_depth_bits_123

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_aggr_pcd_depth_concrete_kappa_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_aggr_pcd_depth_concrete_kappa_123

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_aggr_e2e_tree_and_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_aggr_e2e_tree_and_pcd_bits_123

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_aggr_e2e_canonical_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_aggr_e2e_canonical_bits_123

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_specialized_rangeLeaf_src_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_specialized_rangeLeaf_src_sound

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_specialized_wrapIxvm_src_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_specialized_wrapIxvm_src_sound

/-- info: 'Refine.EndToEnd.CompiledE2E128.compiled_specialized_wrapAggregate_src_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_specialized_wrapAggregate_src_sound

end AxiomFences

end Refine.EndToEnd.CompiledE2E128
