import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.OuterSourceSound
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

end Ix.Cert.ProgramBridge
