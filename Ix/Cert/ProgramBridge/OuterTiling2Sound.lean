import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Aiur.Modules.Correctness

set_option autoImplicit false

/-! # End-to-end outer soundness for `LeanTiling2V1` (`OuterTiling2Sound`)

Composes CertiFRI's tight compact single-proof soundness (both field-balance `OuterCompact` at
`balance := false` AND integer-balance `Model.balanceKeyOk` at `balance := true`, parameterized by
the static pinned-VK offline-certified fixed-trace root hypothesis
`hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`) with the `LeanTiling2V1`
semantic links and consumers (`OuterTiling2Link`):

* **Option B (`MixedCompact`, `Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported`):**
  * `outerVerify_tiling2Mixed_sound`: polymorphic in `balance : Bool` (supports both
    `balance := false` and `balance := true` / `Model.balanceKeyOk`) with `rejectInactive := true`
    (so acceptance automatically enforces `Admissible.fixedActiveOk` and yields the unguarded
    source statement `OuterTiling2MixedSourceHolds`).
  * `outerVerify_tiling2Mixed_sound_of_outerCompact`: directly composes with
    `OuterCompact.outerProfile false` and `OuterCompact.outerKeyCheckPinnedVk` (`balance := false`,
    `rejectInactive := false`), concluding `OuterTiling2MixedSourceHoldsGuarded`.
* **Option C (`SingleCircuit`, `Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported`):**
  * `outerVerify_tiling2Single_sound`: polymorphic in both `balance : Bool` and
    `rejectInactive : Bool`, concluding the unguarded source statement
    `OuterTiling2SingleSourceHolds` (no `rejectInactivePreprocessed` guard needed because
    `trimmed_padded2_request_ne_zero` forces circuit `0` active!).
  * `outerVerify_tiling2Single_sound_of_outerCompact`: directly composes with
    `OuterCompact.outerProfile false` and `OuterCompact.outerKeyCheckPinnedVk` (`balance := false`,
    `rejectInactive := false`), concluding unguarded `OuterTiling2SingleSourceHolds`.
* **`StarkShrinkNarrow` (`StarkVerifierOuterHop`) module-level corollaries:**
  * `modules_evalFn_of_tiling2Mixed`, `modules_evalFn_of_tiling2Single`, and concrete
    specializations for `MultiStark.StarkShrinkNarrow.{recursionProgram, compressWrapProgram,
    FixedHopKey.program}` lifting `Generic.SourceSemantics.EvalFn` to
    `Aiur.Modules.Prepared.EvalFn`. -/

namespace Ix.Cert.ProgramBridge

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.IxVMBridge (batchClaimsFp)
open Aiur Aiur.Circuit Aiur.Optimized
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.SingleCircuit (compactSystemAirs sliceMain)
open Aiur.Generic.SourceSemantics (EvalFn)

/-! ## Acceptance facts including `Admissible.fixedActiveOk` -/

/-- Extends `outerAccept_facts` with `Admissible.fixedActiveOk sys a.preamble = true` whenever
`P.rejectInactivePreprocessed = true`. -/
theorem outerAccept_facts_with_fixedActive {P : Profile} (hma : P.multiArity = true) {k : Key}
    {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hsys : (keyWith k d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes =
      true) :
    let a := compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes
    ∃ hdr : ShardHeader Goldilocks Digest, a.preamble.headers = #[hdr] ∧
      a.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs a.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs a.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys a.preamble = true) := by
  intro a
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg⟩ := outerAccept_facts hma hdec hsys hacc
  refine ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, fun hrej => ?_⟩
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hsys hacc
  rw [compactShape_keyWith] at hchk
  have hpreChk : P.preambleChecks (sys.withFixedCommit d) (oneShardBatch a.claims a.proof) = true := by
    simp only [Profile.singleCheckOf, Bool.and_eq_true] at hchk
    exact hchk.1
  have hfa := (Profile.preambleChecks_spec hpreChk).2.1 hrej
  simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit,
    oneShardBatch, SAttemptPruned.preamble] using hfa

/-! ## Source statements for `LeanTiling2V1` preambles -/

/-- **Option B (`MixedCompact`) source statement**: for every `Tiling2RootSpec` whose narrow
request rows equal `batchClaimsFp pre`, there is a valid compact ROM and a source evaluation
`EvalFn` of `R.name R.args` representing `R.result`. -/
def OuterTiling2MixedSourceHolds {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ R : Tiling2RootSpec L.base,
    batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root →
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result

/-- Guarded Option B source statement for profiles with `rejectInactivePreprocessed = false`:
requires `Admissible.fixedActiveOk sys pre = true` (every preprocessed circuit active). -/
def OuterTiling2MixedSourceHoldsGuarded {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  Admissible.fixedActiveOk sys pre = true → OuterTiling2MixedSourceHolds L pre

/-- **Option C (`SingleCircuit`) source statement**: unconditionally (no `fixedActiveOk` guard
needed!), for every `Tiling2RootSpec` whose narrow request rows equal `batchClaimsFp pre`, there
is a valid compact ROM and a source evaluation `EvalFn` of `R.name R.args` representing `R.result`. -/
def OuterTiling2SingleSourceHolds {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ R : Tiling2RootSpec L.base,
    batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root →
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result

/-! ## Unified tight compact soundness helper (`balance = false` and `balance = true`) -/

/-- Dispatches CertiFRI's tight compact single-proof soundness for either `balance = false`
(`OuterCompact.outerSoundImported_of_check`) or `balance = true` (`outerSoundImportedInt_of_check`,
with `Model.balanceKeyOk` and `oneShardStatementHoldsFieldPlainBase_of_plainBase`), producing
`OuterSoundImported` uniformly in both modes. -/
private theorem outerSoundImported_field_of_balance {P : Profile} {pre : Preset}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast)
    (hdec : decodeKey vkBytes = some key)
    (hsys : key.toSystem = some sys)
    (hkc : P.keyChecksOneShardImported pre vkBytes T balance true = true) :
    OuterSoundImported P vkBytes key sys T := by
  cases balance with
  | false =>
    obtain ⟨k', sys', hdec', hsys', hsound⟩ := outerSoundImported_of_check hpre hkc
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    exact hsound
  | true =>
    obtain ⟨k', sys', hdec', hsys', hsound⟩ := outerSoundImportedInt_of_check hpre hkc
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨h1, h2, h3, h4, verifyM, hcomp, hbound⟩ := hsound
    refine ⟨h1, h2, h3, h4, verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
    refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
    exact ⟨hE.1, fun hp => hE.2 (oneShardStatementHoldsFieldPlainBase_of_plainBase hp)⟩

private theorem outerTiling2Profile_shards {balance rejectInactive : Bool} {profile : String}
    {P : Profile} (hP : outerTiling2Profile balance rejectInactive profile = some P) :
    P.bounds.shards = 1 := by
  unfold outerTiling2Profile outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

private theorem oneShard_tight_bits_124 {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBound 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBound_bits_124 1 _ _ _ Q W (by decide) hN hSQ

/-- Any accepted compact single proof on an `OuterTiling2MixedLink` system forces
`0 < sys.circuits.size`, hence circuit `0` has a preprocessed table (`L.shardFixed`, `L.wideFixed`,
or `L.tableFixed`), ruling out the `keyChecksOneShardNoFixed` branch unconditionally. -/
private theorem outerTiling2Mixed_not_all_isNone {Pf : Profile} (hma : Pf.multiArity = true)
    {vkBytes claims proof : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hv : Pf.verifyCompactSingleBytes vkBytes claims proof = true)
    (hnone : sys.preprocessedIndices.all Option.isNone = true) : False := by
  rw [← Profile.verifyCompactSingleBytesOf_keyedDigest] at hv
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hsys hv
  have hshape : shapeOk sys (compactSingleOf key.compactShape claims proof).proof = true := by
    simp only [Profile.singleCheckOf, Profile.verifySingleOf, hma, ↓reduceIte,
      Bool.and_eq_true] at hchk
    have h2 := hchk.2
    simp only [Stark.verifyTensorMultiArity, Bool.and_eq_true] at h2
    exact h2.1.1
  have hact_sz :
      (compactSingleOf key.compactShape claims proof).proof.active.size = sys.circuits.size := by
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    exact beq_iff_eq.mp h0.1.1.1.1.1.1.1.1.1.1.2
  have hact_ne :
      ¬ (activeIndices (compactSingleOf key.compactShape claims proof).proof.active).isEmpty := by
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h0
    exact Bool.eq_false_iff.mp h0.1.1.1.1.1.1.1.1.1.2
  have hpos : 0 < sys.circuits.size := by
    have hlen :
        0 < (activeIndices (compactSingleOf key.compactShape claims proof).proof.active).length := by
      cases h : activeIndices (compactSingleOf key.compactShape claims proof).proof.active with
      | nil => simp [h] at hact_ne
      | cons _ _ => simp
    have hle :
        (activeIndices (compactSingleOf key.compactShape claims proof).proof.active).length ≤
          (compactSingleOf key.compactShape claims proof).proof.active.size := by
      unfold activeIndices
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  have h0 : (sys.preprocessedIndices.getD 0 none).isSome = true := by
    have hsz := L.size_eq
    by_cases hs : 0 < L.base.S.shards.length
    · exact (L.shardFixed 0 hs).hasFixed
    · by_cases hw : 0 < L.wideUnits.length
      · simpa [Nat.eq_zero_of_not_pos hs] using (L.wideFixed 0 hw).hasFixed
      · have ht : 0 < L.base.tables.length := by omega
        simpa [Nat.eq_zero_of_not_pos hs, Nat.eq_zero_of_not_pos hw] using
          (L.tableFixed 0 ht).hasFixed
  cases hidx : sys.preprocessedIndices[0]? with
  | none => simp [Array.getD_eq_getD_getElem?, hidx] at h0
  | some opt =>
    have hall := Array.all_eq_true_iff_forall_mem.mp hnone opt (Array.mem_of_getElem? hidx)
    simp only [Array.getD_eq_getD_getElem?, hidx, Option.getD_some] at h0
    cases opt <;> simp at hall h0

/-! ## Option B (`MixedCompact`) End-to-End Compact Outer Soundness -/

/-- **End-to-end Option B (`MixedCompact`) outer soundness**, parameterized by:
* `balance : Bool` (`false` = field balance; `true` = integer balance via `Model.balanceKeyOk`
  and `P.statementChecks`),
* the fast pinned-VK structural check
  `hk : outerTiling2KeyCheckPinnedVk balance true profile vkBytes = true`
  (with `rejectInactivePreprocessed = true`, so acceptance enforces `Admissible.fixedActiveOk`),
* `hdec : decodeKey vkBytes = some key` and `hsys : key.toSystem = some sys`,
* the fixed-trace shape check `hT : KeyChecks.fixedTraceOk sys T = true`, and
* the static offline-certified pinned-VK root hypothesis
  `hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`.

Except with probability at most `tightBound 1 NT N SQ Q W`, an accepted compact outer proof
satisfies `OuterTiling2MixedSourceHolds L` (yielding `EvalFn` of the source program via
`Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported`). -/
theorem outerVerify_tiling2Mixed_sound {balance : Bool} {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance true profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk balance true profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
    outerTiling2KeyCheckPinnedVk_spec hk
  rw [hP] at hP'; cases hP'
  rw [hpre] at hpre'; cases hpre'
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hkc := keyChecksOneShardImported_of_pinnedVk hk hP hpre hdec hsys hT hRoot
  have hsound := outerSoundImported_field_of_balance (outerPreset_cases hpre) hdec hsys hkc
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
  have hma : Pf.multiArity = true := outerTiling2Profile_multiArity hP
  have hrej : Pf.rejectInactivePreprocessed = true := outerTiling2Profile_rejectInactive hP
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
  have hckk : (keyWith key out.1.1).check = true := by
    rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
    exact hck
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg, hfa⟩ :=
    outerAccept_facts_with_fixedActive hma (decodeKey_encodeKey _ hwk hckk)
      (toSystem_keyWith hsys hRoot out.1.1) hv
  intro R hclaims
  exact outerTiling2Mixed_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact (hfa hrej)
    hheights hdeg hclaims

/-- **Option B (`MixedCompact`) UNGUARDED soundness directly under
`OuterCompact.outerProfileStrict false`** (`rejectInactivePreprocessed := true`) and
`outerTiling2KeyCheckPinnedVk false true`, closing the `Admissible.fixedActiveOk` gap for
Option B in Lean (matching Rust `tiling2_backend::check_all_preprocessed_active`). -/
theorem outerVerify_tiling2Mixed_sound_of_outerCompactStrict {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  outerVerify_tiling2Mixed_sound (balance := false)
    (by rwa [← outerProfileStrict_eq_outerTiling2Profile]) hpre L hdec hsys hk hT hRoot

/-- **Option B (`MixedCompact`) soundness directly under `OuterCompact.outerProfile false` and
`OuterCompact.outerKeyCheckPinnedVk`** (`balance := false`, `rejectInactive := false`, static
pinned-VK `hRoot`), concluding `OuterTiling2MixedSourceHoldsGuarded L` (note: Option B callers
should use `outerVerify_tiling2Mixed_sound_of_outerCompactStrict` with `outerAcceptsStrict`, or
use Option C `SingleCircuit` (`outerVerify_tiling2Single_sound_of_outerCompact`) which is
unconditionally sound even under `outerProfile`). -/
theorem outerVerify_tiling2Mixed_sound_of_outerCompact {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerKeyCheckPinnedVk profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHoldsGuarded L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
    outerKeyCheckPinnedVk_spec hk
  rw [hP] at hP'; cases hP'
  rw [hpre] at hpre'; cases hpre'
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hkc := keyChecksOneShardImported_of_outerKeyCheckPinnedVk hk hP hpre hdec hsys hT hRoot
  have hsound := outerSoundImported_field_of_balance (balance := false) (outerPreset_cases hpre)
    hdec hsys hkc
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
  have hma : Pf.multiArity = true :=
    outerTiling2Profile_multiArity (balance := false) (rejectInactive := false)
      (by rwa [outerTiling2Profile_false_false])
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
  have hckk : (keyWith key out.1.1).check = true := by
    rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
    exact hck
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk) (toSystem_keyWith hsys hRoot out.1.1) hv
  intro hfa R hclaims
  exact outerTiling2Mixed_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact hfa
    hheights hdeg hclaims

/-! ## Option C (`SingleCircuit`) End-to-End Compact Outer Soundness -/

/-- **End-to-end Option C (`SingleCircuit`) outer soundness**, parameterized by:
* `balance : Bool` (`false` = field balance; `true` = integer balance via `Model.balanceKeyOk`
  and `P.statementChecks`),
* `rejectInactive : Bool` (either `false` or `true` — Option C proves circuit `0` active
  automatically via `trimmed_padded2_request_ne_zero`!),
* the fast pinned-VK structural check
  `hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true`,
* `hdec : decodeKey vkBytes = some key` and `hsys : key.toSystem = some sys`,
* the fixed-trace shape check `hT : KeyChecks.fixedTraceOk sys T = true`, and
* the static offline-certified pinned-VK root hypothesis
  `hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`.

Except with probability at most `tightBound 1 NT N SQ Q W`, an accepted compact outer proof
satisfies the unguarded `OuterTiling2SingleSourceHolds L` (yielding `EvalFn` of the source
program via `Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported`). -/
theorem outerVerify_tiling2Single_sound {balance rejectInactive : Bool} {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
    outerTiling2KeyCheckPinnedVk_spec hk
  rw [hP] at hP'; cases hP'
  rw [hpre] at hpre'; cases hpre'
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hkc := keyChecksOneShardImported_of_pinnedVk hk hP hpre hdec hsys hT hRoot
  have hsound := outerSoundImported_field_of_balance (outerPreset_cases hpre) hdec hsys hkc
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
  have hma : Pf.multiArity = true := outerTiling2Profile_multiArity hP
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
  have hckk : (keyWith key out.1.1).check = true := by
    rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
    exact hck
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk) (toSystem_keyWith hsys hRoot out.1.1) hv
  intro R hclaims
  exact outerTiling2Single_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact
    hheights hdeg hclaims

/-- **Option C (`SingleCircuit`) soundness directly under `OuterCompact.outerProfile false` and
`OuterCompact.outerKeyCheckPinnedVk`** (`balance := false`, `rejectInactive := false`, static
pinned-VK `hRoot`), concluding the unguarded `OuterTiling2SingleSourceHolds L`. -/
theorem outerVerify_tiling2Single_sound_of_outerCompact {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerKeyCheckPinnedVk profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  outerVerify_tiling2Single_sound (balance := false) (rejectInactive := false)
    (by rwa [outerTiling2Profile_false_false]) hpre L hdec hsys
    (by rwa [outerTiling2KeyCheckPinnedVk_false_false]) hT hRoot

/-! ## Direct composition with `OuterCompact.outerVerify_sound` (live fixed-trace bytes) -/

/-- **Option C (`SingleCircuit`) corollary composing directly with `OuterCompact.outerVerify_sound`**:
when `outerAccepts false profile vkBytes claims proof = true` and the live fixed-trace checker
`outerKeyCheck false profile vkBytes fixed = true` accepts, `OuterCompact.outerVerify_sound`
discharges `hT` and `hRoot` automatically (no offline root hypothesis needed!). -/
theorem outerVerify_tiling2Single_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts false profile vkBytes claims proof = true)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              tightBound 1 NT N SQ Q W := by
  obtain ⟨Pf, pre, k', hP, hpre, hdec', hv, hcase⟩ := outerVerify_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    have h0 : (sys.preprocessedIndices.getD 0 none).isSome = true := L.packedFixed.hasFixed
    cases hidx : sys.preprocessedIndices[0]? with
    | none =>
      simp [Array.getD_eq_getD_getElem?, hidx] at h0
    | some opt =>
      have hall := Array.all_eq_true_iff_forall_mem.mp hnone opt (Array.mem_of_getElem? hidx)
      simp only [Array.getD_eq_getD_getElem?, hidx, Option.getD_some] at h0
      cases opt <;> simp at hall h0
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, hck, -, hRoot, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨k2, sys2, hdec2, hsys2, hsound⟩ :=
      outerSoundImported_of_check (outerPreset_cases hpre) himp
    rw [hdec] at hdec2; cases hdec2
    rw [hsys] at hsys2; cases hsys2
    obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
    have hma : Pf.multiArity = true :=
      outerTiling2Profile_multiArity (balance := false) (rejectInactive := false)
        (by rwa [outerTiling2Profile_false_false])
    refine ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
    refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
    obtain ⟨haccE, hns⟩ := hE
    refine ⟨haccE, fun hst => hns ?_⟩
    obtain ⟨G, -, hvE⟩ := haccE
    have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
    have hckk : (keyWith key out.1.1).check = true := by
      rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
      exact hck
    obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
      outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk)
        (toSystem_keyWith hsys hRoot out.1.1) hvE
    intro R hclaims
    exact outerTiling2Single_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact
      hheights hdeg hclaims

/-! ## 124-bit corollaries, live Option B (`outerAcceptsStrict`), and `OuterCompiled` bridges -/

/-- **124-bit Option B (`MixedCompact`) unguarded soundness** (polymorphic in `balance : Bool`,
with `rejectInactive := true`, Decision #7 pinned-VK structural check + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Mixed_sound_bits_124 {balance : Bool} {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance true profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk balance true profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_le_of_min_le (hbound A adv Q W hQ hW output)
      (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP) Q W)⟩

/-- **124-bit Option B (`MixedCompact`) unguarded soundness under `outerProfileStrict false`**
(`balance := false`, `rejectInactive := true`, Decision #7 pinned-VK + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Mixed_sound_of_outerCompactStrict_bits_124 {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  outerVerify_tiling2Mixed_sound_bits_124 (balance := false)
    (by rwa [← outerProfileStrict_eq_outerTiling2Profile]) hpre L hdec hsys hk hT hRoot

/-- **Live-`outerKeyCheck` Option B (`MixedCompact`) soundness under plain `outerAccepts false`**
(tight bound, guarded by `Admissible.fixedActiveOk` because `rejectInactivePreprocessed = false`). -/
theorem outerVerify_tiling2Mixed_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts false profile vkBytes claims proof = true)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              tightBound 1 NT N SQ Q W := by
  obtain ⟨Pf, pre, k', hP, hpre, hdec', hv, hcase⟩ := outerVerify_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  have hma : Pf.multiArity = true :=
    outerTiling2Profile_multiArity (balance := false) (rejectInactive := false)
      (by rwa [outerTiling2Profile_false_false])
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    exact outerTiling2Mixed_not_all_isNone hma L hdec hsys hv hnone
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, hck, -, hRoot, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨k2, sys2, hdec2, hsys2, hsound⟩ :=
      outerSoundImported_of_check (outerPreset_cases hpre) himp
    rw [hdec] at hdec2; cases hdec2
    rw [hsys] at hsys2; cases hsys2
    obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
    refine ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
    refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
    obtain ⟨haccE, hns⟩ := hE
    refine ⟨haccE, fun hst => hns ?_⟩
    obtain ⟨G, -, hvE⟩ := haccE
    have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
    have hckk : (keyWith key out.1.1).check = true := by
      rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
      exact hck
    obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
      outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk)
        (toSystem_keyWith hsys hRoot out.1.1) hvE
    intro hfa R hclaims
    exact outerTiling2Mixed_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact hfa
      hheights hdeg hclaims

/-- **Live-`outerKeyCheck` Option B (`MixedCompact`) UNGUARDED soundness under
`outerAcceptsStrict false`** (`rejectInactivePreprocessed = true`, tight bound): discharges
`hT`, `hRoot`, and `Admissible.fixedActiveOk` automatically with zero extra hypotheses. -/
theorem outerVerify_tiling2Mixed_sound_of_outerVerifyStrict
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict false profile vkBytes claims proof = true)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              tightBound 1 NT N SQ Q W := by
  obtain ⟨Pf, pre, k', hP, hpre, hdec', hv, hcase⟩ := outerVerify_strict_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  have hP2 : outerTiling2Profile false true profile = some Pf := by
    rwa [← outerProfileStrict_eq_outerTiling2Profile]
  have hma : Pf.multiArity = true := outerTiling2Profile_multiArity hP2
  have hrej : Pf.rejectInactivePreprocessed = true := outerTiling2Profile_rejectInactive hP2
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    exact outerTiling2Mixed_not_all_isNone hma L hdec hsys hv hnone
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, hck, -, hRoot, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨k2, sys2, hdec2, hsys2, hsound⟩ :=
      outerSoundImported_of_check (outerPreset_cases hpre) himp
    rw [hdec] at hdec2; cases hdec2
    rw [hsys] at hsys2; cases hsys2
    obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
    refine ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
    refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
    obtain ⟨haccE, hns⟩ := hE
    refine ⟨haccE, fun hst => hns ?_⟩
    obtain ⟨G, -, hvE⟩ := haccE
    have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
    have hckk : (keyWith key out.1.1).check = true := by
      rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hRoot]
      exact hck
    obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg, hfa⟩ :=
      outerAccept_facts_with_fixedActive hma (decodeKey_encodeKey _ hwk hckk)
        (toSystem_keyWith hsys hRoot out.1.1) hvE
    intro R hclaims
    exact outerTiling2Mixed_evalFn_of_fieldPlainBase L R hst hpre' hmsgs hact (hfa hrej)
      hheights hdeg hclaims

/-- **124-bit live-`outerKeyCheck` Option B (`MixedCompact`) UNGUARDED soundness under
`outerAcceptsStrict false`**. -/
theorem outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict false profile vkBytes claims proof = true)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨Pf, pre, k', hP, _, hdec', hv, hcase⟩ := outerVerify_strict_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  have hP2 : outerTiling2Profile false true profile = some Pf := by
    rwa [← outerProfileStrict_eq_outerTiling2Profile]
  have hma : Pf.multiArity = true := outerTiling2Profile_multiArity hP2
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    exact outerTiling2Mixed_not_all_isNone hma L hdec hsys hv hnone
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, -, hT, -, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨Pf', hP', hv', verifyM, hcomp, hbound⟩ :=
      outerVerify_tiling2Mixed_sound_of_outerVerifyStrict L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-- **124-bit Option C (`SingleCircuit`) unguarded soundness** (polymorphic in `balance` and
`rejectInactive`, Decision #7 pinned-VK structural check + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Single_sound_bits_124 {balance rejectInactive : Bool}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Single_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_le_of_min_le (hbound A adv Q W hQ hW output)
      (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP) Q W)⟩

/-- **124-bit Option C (`SingleCircuit`) unguarded soundness under `outerProfile false`** and
`outerKeyCheckPinnedVk` (Decision #7 pinned-VK + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Single_sound_of_outerCompact_bits_124 {profile : String}
    {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerKeyCheckPinnedVk profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  outerVerify_tiling2Single_sound_bits_124 (balance := false) (rejectInactive := false)
    (by rwa [outerTiling2Profile_false_false]) hpre L hdec hsys
    (by rwa [outerTiling2KeyCheckPinnedVk_false_false]) hT hRoot

/-- **124-bit live-`outerKeyCheck` Option C (`SingleCircuit`) unguarded soundness** composing
directly with `outerAccepts false` and `outerKeyCheck false`. -/
theorem outerVerify_tiling2Single_sound_of_outerVerify_bits_124
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts false profile vkBytes claims proof = true)
    (hk : outerKeyCheck false profile vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨Pf, _, k', hP, _, hdec', _, hcase⟩ := outerVerify_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    have h0 : (sys.preprocessedIndices.getD 0 none).isSome = true := L.packedFixed.hasFixed
    cases hidx : sys.preprocessedIndices[0]? with
    | none => simp [Array.getD_eq_getD_getElem?, hidx] at h0
    | some opt =>
      have hall := Array.all_eq_true_iff_forall_mem.mp hnone opt (Array.mem_of_getElem? hidx)
      simp only [Array.getD_eq_getD_getElem?, hidx, Option.getD_some] at h0
      cases opt <;> simp at hall h0
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, -, hT, -, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨Pf', hP', hv', verifyM, hcomp, hbound⟩ :=
      outerVerify_tiling2Single_sound_of_outerVerify L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    have hP2 : outerTiling2Profile false false profile = some Pf := by
      rwa [outerTiling2Profile_false_false]
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-! ## Bridging compiled EP1 `"balanced"` verifiers (`OuterCompiled`) directly to `OuterTiling2` -/

/-- **Compiled EP1 `"balanced"` → Option C (`SingleCircuit`) 124-bit unguarded soundness**
(direct consumer form with live `outerKeyCheck`). -/
theorem verifyEp1BalancedCompiled_tiling2Single_sound_bits_124
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (h : verifyEp1BalancedCompiled bs = true)
    (hframe : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile false "balanced" = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [verifyEp1BalancedCompiled_eq] at h
  unfold verifyEp1BalancedSpec at h
  rw [hframe] at h
  exact outerVerify_tiling2Single_sound_of_outerVerify_bits_124 L h hk hdec hsys hfixed

/-- **Route D `Ep1Bridge`-shaped 124-bit unguarded soundness (`E_thm`)** connecting the shipped
compiled verifier `verifyEp1BalancedCompiled` directly to Option C (`OuterTiling2SingleSourceHolds`)
under live `outerKeyCheck`. -/
theorem verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1
    (bs : ByteArray) (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (key : Key) (sys : System Goldilocks Digest)
        (T : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some key →
        key.toSystem = some sys →
        fixedTraceOfBytes fixed = some T →
        ∀ L : OuterTiling2SingleLink sys T,
          ∃ Pf, outerProfile false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
            let NT := fixedRootQueries starkModel sys T
            ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
              ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
                (∀ vk, (adv vk).QueryBound Q) →
                (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
                ∀ output : A → ByteArray × ByteArray,
                  prob (fun out l =>
                      (∃ G : DomainSep.KeyedInput → Digest,
                        (∀ x y, l.dlookup x = some y → G x = y) ∧
                        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                          (output out.1.2).1 (output out.1.2).2 = true) ∧
                      ¬ OuterTiling2SingleSourceHolds L
                        (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                          (output out.1.2).2).preamble)
                    (byteExperiment verifyM (keyedAdversary key sys T adv)
                      fun p => (p.1, compactSingleOf (keyWith key default).compactShape
                        (output p.2).1 (output p.2).2)) [] ≤
                    (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc⟩ :=
    verifyEp1BalancedCompiled_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun _ _ _ _ hk hdec hsys hfixed L =>
      outerVerify_tiling2Single_sound_of_outerVerify_bits_124 L hacc hk hdec hsys hfixed⟩

/-- **Route D `Ep1Bridge`-shaped Decision #7 pinned-VK 124-bit unguarded soundness (`E_thm`)**
connecting `verifyEp1BalancedCompiled` directly to Option C (`OuterTiling2SingleSourceHolds`)
under `outerKeyCheckPinnedVk "balanced"` + offline-certified `(hT, hRoot)`. -/
theorem verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1
    (bs : ByteArray) (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
        outerKeyCheckPinnedVk "balanced" vkBytes = true →
        decodeKey vkBytes = some key →
        key.toSystem = some sys →
        KeyChecks.fixedTraceOk sys T = true →
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] →
        ∀ L : OuterTiling2SingleLink sys T,
          ∃ Pf, outerProfile false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
            let NT := fixedRootQueries starkModel sys T
            ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
              ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
                (∀ vk, (adv vk).QueryBound Q) →
                (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
                ∀ output : A → ByteArray × ByteArray,
                  prob (fun out l =>
                      (∃ G : DomainSep.KeyedInput → Digest,
                        (∀ x y, l.dlookup x = some y → G x = y) ∧
                        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                          (output out.1.2).1 (output out.1.2).2 = true) ∧
                      ¬ OuterTiling2SingleSourceHolds L
                        (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                          (output out.1.2).2).preamble)
                    (byteExperiment verifyM (keyedAdversary key sys T adv)
                      fun p => (p.1, compactSingleOf (keyWith key default).compactShape
                        (output p.2).1 (output p.2).2)) [] ≤
                    (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc⟩ :=
    verifyEp1BalancedCompiled_frame_accepts h
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun key sys T hk hdec hsys hT hRoot L => ?_⟩
  obtain ⟨Pf, pre, _, _, hP, hpre, -, -, -, -, -, -, -⟩ := outerKeyCheckPinnedVk_spec hk
  have hv : Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true := by
    unfold outerAccepts at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Single_sound_of_outerCompact_bits_124 hP hpre L hdec hsys hk hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Strict compiled EP1 `"balanced"` → Option B (`MixedCompact`) 124-bit UNGUARDED soundness**
(direct consumer form with live `outerKeyCheck`). -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (h : verifyEp1BalancedCompiledStrict bs = true)
    (hframe : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict false "balanced" = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [verifyEp1BalancedCompiledStrict_eq] at h
  unfold verifyEp1BalancedSpecStrict at h
  rw [hframe] at h
  exact outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124 L h hk hdec hsys hfixed

/-- **Route D `Ep1Bridge`-shaped 124-bit UNGUARDED Option B soundness (`E_thm`)** connecting
`verifyEp1BalancedCompiledStrict` directly to `OuterTiling2MixedSourceHolds` under live
`outerKeyCheck`. -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1
    (bs : ByteArray) (h : verifyEp1BalancedCompiledStrict bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (key : Key) (sys : System Goldilocks Digest)
        (T : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some key →
        key.toSystem = some sys →
        fixedTraceOfBytes fixed = some T →
        ∀ L : OuterTiling2MixedLink sys T,
          ∃ Pf, outerProfileStrict false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
            let NT := fixedRootQueries starkModel sys T
            ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
              ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
                (∀ vk, (adv vk).QueryBound Q) →
                (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
                ∀ output : A → ByteArray × ByteArray,
                  prob (fun out l =>
                      (∃ G : DomainSep.KeyedInput → Digest,
                        (∀ x y, l.dlookup x = some y → G x = y) ∧
                        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                          (output out.1.2).1 (output out.1.2).2 = true) ∧
                      ¬ OuterTiling2MixedSourceHolds L
                        (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                          (output out.1.2).2).preamble)
                    (byteExperiment verifyM (keyedAdversary key sys T adv)
                      fun p => (p.1, compactSingleOf (keyWith key default).compactShape
                        (output p.2).1 (output p.2).2)) [] ≤
                    (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc⟩ :=
    verifyEp1BalancedCompiledStrict_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun _ _ _ _ hk hdec hsys hfixed L =>
      outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124 L hacc hk hdec hsys hfixed⟩

/-- **Route D `Ep1Bridge`-shaped Decision #7 pinned-VK 124-bit UNGUARDED Option B soundness
(`E_thm`)** connecting `verifyEp1BalancedCompiledStrict` directly to `OuterTiling2MixedSourceHolds`
under `outerTiling2KeyCheckPinnedVk false true "balanced"` + offline-certified `(hT, hRoot)`. -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1
    (bs : ByteArray) (h : verifyEp1BalancedCompiledStrict bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
        outerTiling2KeyCheckPinnedVk false true "balanced" vkBytes = true →
        decodeKey vkBytes = some key →
        key.toSystem = some sys →
        KeyChecks.fixedTraceOk sys T = true →
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] →
        ∀ L : OuterTiling2MixedLink sys T,
          ∃ Pf, outerProfileStrict false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
            let NT := fixedRootQueries starkModel sys T
            ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
              ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
                (∀ vk, (adv vk).QueryBound Q) →
                (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
                ∀ output : A → ByteArray × ByteArray,
                  prob (fun out l =>
                      (∃ G : DomainSep.KeyedInput → Digest,
                        (∀ x y, l.dlookup x = some y → G x = y) ∧
                        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                          (output out.1.2).1 (output out.1.2).2 = true) ∧
                      ¬ OuterTiling2MixedSourceHolds L
                        (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                          (output out.1.2).2).preamble)
                    (byteExperiment verifyM (keyedAdversary key sys T adv)
                      fun p => (p.1, compactSingleOf (keyWith key default).compactShape
                        (output p.2).1 (output p.2).2)) [] ≤
                    (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc⟩ :=
    verifyEp1BalancedCompiledStrict_frame_accepts h
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun key sys T hk hdec hsys hT hRoot L => ?_⟩
  obtain ⟨Pf, pre, _, _, hP2, hpre, -, -, -, -, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec hk
  have hP : outerProfileStrict false "balanced" = some Pf := by
    rwa [outerProfileStrict_eq_outerTiling2Profile]
  have hv : Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true := by
    unfold outerAcceptsStrict at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_sound_of_outerCompactStrict_bits_124 hP hpre L hdec hsys hk hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit GUARDED Option B soundness (`E_thm`)** for the plain
compiled verifier `verifyEp1BalancedCompiled` (`rejectInactivePreprocessed = false`), making the
`Admissible.fixedActiveOk` guard (`OuterTiling2MixedSourceHoldsGuarded`) explicit. Callers wanting
unguarded Option B should use `verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1`. -/
theorem verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1
    (bs : ByteArray) (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (key : Key) (sys : System Goldilocks Digest)
        (T : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some key →
        key.toSystem = some sys →
        fixedTraceOfBytes fixed = some T →
        ∀ L : OuterTiling2MixedLink sys T,
          ∃ Pf, outerProfile false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
            let NT := fixedRootQueries starkModel sys T
            ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
              ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
                (∀ vk, (adv vk).QueryBound Q) →
                (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
                ∀ output : A → ByteArray × ByteArray,
                  prob (fun out l =>
                      (∃ G : DomainSep.KeyedInput → Digest,
                        (∀ x y, l.dlookup x = some y → G x = y) ∧
                        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                          (output out.1.2).1 (output out.1.2).2 = true) ∧
                      ¬ OuterTiling2MixedSourceHoldsGuarded L
                        (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                          (output out.1.2).2).preamble)
                    (byteExperiment verifyM (keyedAdversary key sys T adv)
                      fun p => (p.1, compactSingleOf (keyWith key default).compactShape
                        (output p.2).1 (output p.2).2)) [] ≤
                    (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc⟩ :=
    verifyEp1BalancedCompiled_frame_accepts h
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun fixed key sys T hk hdec hsys hfixed L => ?_⟩
  obtain ⟨Pf, _, k', hP, _, hdec', hv, hcase⟩ := outerVerify_hypotheses hacc hk
  rw [hdec] at hdec'; cases hdec'
  have hP2 : outerTiling2Profile false false "balanced" = some Pf := by
    rwa [outerTiling2Profile_false_false]
  have hma : Pf.multiArity = true := outerTiling2Profile_multiArity hP2
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    rw [hsys] at hsys'; cases hsys'
    exact outerTiling2Mixed_not_all_isNone hma L hdec hsys hv hnone
  · rw [hfixed] at hT'; cases hT'
    obtain ⟨k'', sys', hdec'', hsys', hw, -, hT, -, -⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdec] at hdec''; cases hdec''
    rw [hsys] at hsys'; cases hsys'
    obtain ⟨Pf', hP', hv', verifyM, hcomp, hbound⟩ :=
      outerVerify_tiling2Mixed_sound_of_outerVerify L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-! ## Lifting `EvalFn` to `Aiur.Modules.Prepared.EvalFn` for `StarkShrinkNarrow` (`StarkVerifierOuterHop`) -/

/-- Lift `OuterTiling2MixedSourceHolds` to `Aiur.Modules.Prepared.EvalFn` for any prepared
`Aiur.Modules.Program Fp` whose `environment.source` matches `L.base.source`. -/
theorem modules_evalFn_of_tiling2Mixed {prog : Modules.Program Fp}
    (prep : Modules.Prepared prog)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceHolds L pre)
    {extName : String} {sel : Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn extName R.args value heap := by
  obtain ⟨_, _, value, heap, hev, _⟩ := hholds R hclaims
  refine ⟨value, heap, sel, hfind, ?_⟩
  rw [← hname, ← hsrc]
  exact hev

/-- Lift `OuterTiling2SingleSourceHolds` to `Aiur.Modules.Prepared.EvalFn` for any prepared
`Aiur.Modules.Program Fp` whose `environment.source` matches `L.base.source`. -/
theorem modules_evalFn_of_tiling2Single {prog : Modules.Program Fp}
    (prep : Modules.Prepared prog)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceHolds L pre)
    {extName : String} {sel : Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn extName R.args value heap := by
  obtain ⟨_, _, value, heap, hev, _⟩ := hholds R hclaims
  refine ⟨value, heap, sel, hfind, ?_⟩
  rw [← hname, ← hsrc]
  exact hev

/-- Specialization to `MultiStark.StarkShrinkNarrow.recursionProgram` (`StarkVerifierOuterHop` at
`MultiStark::verify_multi_stark_proof`) under Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_recursion_evalFn_of_mixed
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowRecursionEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn narrowRecursionEntry R.args value heap :=
  modules_evalFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

/-- Specialization to `MultiStark.StarkShrinkNarrow.recursionProgram` (`StarkVerifierOuterHop` at
`MultiStark::verify_multi_stark_proof`) under Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_recursion_evalFn_of_single
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowRecursionEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn narrowRecursionEntry R.args value heap :=
  modules_evalFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-- Specialization to `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`)
under Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_compressWrap_evalFn_of_single
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowCompressWrapEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn narrowCompressWrapEntry R.args value heap :=
  modules_evalFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-- Specialization to `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`
(`FixedHop::verify_root` / `FixedHop::verify_pinned`) under Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_fixedHop_evalFn_of_single (predKey : ByteArray)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceHolds L pre)
    {extName : String}
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn extName R.args value heap :=
  modules_evalFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.outerAccept_facts_with_fixedActive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerAccept_facts_with_fixedActive

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerCompact

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerCompactStrict

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound_of_outerCompact

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound_of_outerVerify

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_evalFn_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_recursion_evalFn_of_mixed

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_evalFn_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_recursion_evalFn_of_single

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_compressWrap_evalFn_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_compressWrap_evalFn_of_single

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_evalFn_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_fixedHop_evalFn_of_single

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerCompactStrict_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerVerify

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerVerifyStrict

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound_of_outerCompact_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_sound_of_outerVerify_bits_124

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiled_tiling2Single_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1

end Ix.Cert.ProgramBridge
