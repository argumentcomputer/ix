import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterZkSourceSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Aiur.Modules.Correctness

set_option autoImplicit false

/-! # End-to-end outer soundness for `LeanTiling2V1` (`OuterTiling2Sound`)

Composes CertiFRI's tight compact single-proof soundness — across transparent (`OuterCompact` at
`balance := false`, integer-balance `Model.balanceKeyOk` at `balance := true`, and strict
`outerAcceptsStrict`), hiding (`--stark-zk`, `v6-zk` at `123.7` / `123` bits), and Route D compiled
EP1 `"balanced"` (`OuterCompiled`, both standard and strict), for both live-`fixed` key checks and
pinned-VK structural key checks (`outerKeyCheckPinnedVk` / `outerZkKeyCheckPinnedVk` + offline
fixed-trace root `hRoot`) — with the `LeanTiling2V1` semantic links and consumers
(`OuterTiling2Link`):

* **Option B (`MixedCompact`, `Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported{,_claimed}`):**
  * Transparent (`outerVerify_tiling2Mixed_sound*`, `outerVerify_tiling2Mixed_obs_sound*`),
    hiding (`outerVerify_zk_tiling2Mixed_sound*`, `outerVerify_zk_tiling2Mixed_obs_sound*`), and
    Route D compiled EP1 (`verifyEp1BalancedCompiledStrict_tiling2Mixed_*`) theorems; setting
    `rejectInactive := true` (`outerAcceptsStrict`) enforces `Admissible.fixedActiveOk`
    automatically and yields unguarded `OuterTiling2MixedSource{,Obs}Holds`.
* **Option C (`SingleCircuit`, `Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported{,_claimed}`):**
  * Transparent (`outerVerify_tiling2Single_sound*`, `outerVerify_tiling2Single_obs_sound*`),
    hiding (`outerVerify_zk_tiling2Single_sound*`, `outerVerify_zk_tiling2Single_obs_sound*`), and
    Route D compiled EP1 (`verifyEp1BalancedCompiled_tiling2Single_*`) theorems concluding unguarded
    `OuterTiling2SingleSource{,Obs}Holds` (no `rejectInactivePreprocessed` guard needed because
    `trimmed_padded2_request_ne_zero` forces circuit `0` active).
* **`StarkShrinkNarrow` module-level `EvalFn` & claimed `ObsFn + FieldArgsBoundedOn (2 ^ 39)` bridges:**
  * `modules_{evalFn,obsFn}_of_tiling2{Mixed,Single}` and concrete specializations for
    `MultiStark.StarkShrinkNarrow.{recursionProgram, compressWrapProgram, FixedHopKey.program}`
    lifting `Generic.SourceSemantics.{EvalFn,ObsFn}` to `Aiur.Modules.Prepared.{EvalFn,ObsFn}`.
* **Outer claim validation → `requestClaimRows` bridges (`OuterClaimBridges`):**
  * `batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_{single,zk}` (`1..=8`-hop
    checked `LeanTiling2V1`) and `batchClaimsFp_of_outerClaimOk_{single,zk}` (3-argument fallback). -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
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
open Aiur.Generic.SourceSemantics (EvalFn ObsFn CallsInROM ClaimTable CallsClaimed FieldArgsBoundedOn)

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

/-- **Option B (`MixedCompact`) observed/claimed source statement**: for every `Tiling2RootSpec`
whose narrow request rows equal `batchClaimsFp pre`, there is a valid compact ROM and an observed
source execution `ObsFn` of `R.name R.args` representing `R.result`, with `CallsInROM`,
`ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)`. -/
def OuterTiling2MixedSourceObsHolds {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ R : Tiling2RootSpec L.base,
    batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root →
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)

theorem OuterTiling2MixedSourceObsHolds.toSourceHolds {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {L : OuterTiling2MixedLink sys T}
    {pre : BatchPreamble Goldilocks Digest} (h : OuterTiling2MixedSourceObsHolds L pre) :
    OuterTiling2MixedSourceHolds L pre := by
  intro R hclaims
  obtain ⟨mainT, hvalid, value, heap, _, _, hobs, hrep, -, -, -, -⟩ := h R hclaims
  exact ⟨mainT, hvalid, value, heap, hobs.erase, hrep⟩

/-- Guarded Option B observed/claimed source statement for profiles with
`rejectInactivePreprocessed = false`: requires `Admissible.fixedActiveOk sys pre = true`. -/
def OuterTiling2MixedSourceObsHoldsGuarded {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  Admissible.fixedActiveOk sys pre = true → OuterTiling2MixedSourceObsHolds L pre

theorem OuterTiling2MixedSourceObsHoldsGuarded.toSourceHoldsGuarded
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L : OuterTiling2MixedLink sys T} {pre : BatchPreamble Goldilocks Digest}
    (h : OuterTiling2MixedSourceObsHoldsGuarded L pre) :
    OuterTiling2MixedSourceHoldsGuarded L pre :=
  fun hfa => (h hfa).toSourceHolds

/-- **Option C (`SingleCircuit`) observed/claimed source statement**: unconditionally (no
`fixedActiveOk` guard needed!), for every `Tiling2RootSpec` whose narrow request rows equal
`batchClaimsFp pre`, there is a valid compact ROM and an observed source execution `ObsFn` of
`R.name R.args` representing `R.result`, with `CallsInROM`, `ClaimTable`, `CallsClaimed`, and
`FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)`. -/
def OuterTiling2SingleSourceObsHolds {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ R : Tiling2RootSpec L.base,
    batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root →
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)

theorem OuterTiling2SingleSourceObsHolds.toSourceHolds {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {L : OuterTiling2SingleLink sys T}
    {pre : BatchPreamble Goldilocks Digest} (h : OuterTiling2SingleSourceObsHolds L pre) :
    OuterTiling2SingleSourceHolds L pre := by
  intro R hclaims
  obtain ⟨main, hvalid, value, heap, _, _, hobs, hrep, -, -, -, -⟩ := h R hclaims
  exact ⟨main, hvalid, value, heap, hobs.erase, hrep⟩

private theorem prob_mono_weaken {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {A : α → Log ByteAns → Prop} {P Q : α → Prop} {B : ℝ} (himp : ∀ a, P a → Q a)
    (h : prob (fun out l => A out l ∧ ¬ P out) c l ≤ B) :
    prob (fun out l => A out l ∧ ¬ Q out) c l ≤ B :=
  le_trans (prob_mono (fun out _ hE => ⟨hE.1, fun hp => hE.2 (himp out hp)⟩) _ _) h

/-! ## Unified tight compact soundness helper (`balance = false` and `balance = true`) -/

/-- Dispatches CertiFRI's tight compact single-proof soundness for either `balance = false`
(`OuterCompact.outerSoundImported_of_check`) or `balance = true` (`outerSoundImportedInt_of_check`,
with `Model.balanceKeyOk` and `oneShardStatementHoldsFieldPlainBase_of_plainBase`), producing
`OuterSoundImported` uniformly in both modes. -/
private theorem outerSoundImported_field_of_balance {P : Profile} {pre : Preset}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast ∨
      pre = .balancedLb5 ∨ pre = .ultraZkLb5 ∨ pre = .fastLb5)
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

/-- **End-to-end Option B (`MixedCompact`) observed/claimed outer soundness** (delivering
`OuterTiling2MixedSourceObsHolds`, including `ObsFn`, `CallsInROM`, `ClaimTable`, `CallsClaimed`,
and `FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)`). -/
theorem outerVerify_tiling2Mixed_obs_sound {balance : Bool} {profile : String}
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
              ¬ OuterTiling2MixedSourceObsHolds L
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
  exact outerTiling2Mixed_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact (hfa hrej)
    hheights hdeg hclaims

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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_obs_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHolds.toSourceHolds)
      (hbound A adv Q W hQ hW output)⟩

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

/-- **Option B (`MixedCompact`) guarded observed/claimed soundness** under
`OuterCompact.outerProfile false` and `OuterCompact.outerKeyCheckPinnedVk`. -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerCompact {profile : String}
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
              ¬ OuterTiling2MixedSourceObsHoldsGuarded L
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
  exact outerTiling2Mixed_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact hfa
    hheights hdeg hclaims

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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompact hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHoldsGuarded.toSourceHoldsGuarded)
      (hbound A adv Q W hQ hW output)⟩

/-! ## Option C (`SingleCircuit`) End-to-End Compact Outer Soundness -/

/-- **End-to-end Option C (`SingleCircuit`) observed/claimed outer soundness** (unconditionally
delivering `OuterTiling2SingleSourceObsHolds`, including `ObsFn`, `CallsInROM`, `ClaimTable`,
`CallsClaimed`, and `FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)`). -/
theorem outerVerify_tiling2Single_obs_sound {balance rejectInactive : Bool} {profile : String}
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
              ¬ OuterTiling2SingleSourceObsHolds L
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
  exact outerTiling2Single_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact
    hheights hdeg hclaims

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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Single_obs_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2SingleSourceObsHolds.toSourceHolds)
      (hbound A adv Q W hQ hW output)⟩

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

/-- **Option C (`SingleCircuit`) live-`outerKeyCheck` observed/claimed soundness** composing
directly with `OuterCompact.outerVerify_sound`. -/
theorem outerVerify_tiling2Single_obs_sound_of_outerVerify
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
                ¬ OuterTiling2SingleSourceObsHolds L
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
    exact outerTiling2Single_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact
      hheights hdeg hclaims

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
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Single_obs_sound_of_outerVerify L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2SingleSourceObsHolds.toSourceHolds)
      (hbound A adv Q W hQ hW output)⟩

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

/-- **Live-`outerKeyCheck` Option B (`MixedCompact`) observed/claimed soundness** under plain
`outerAccepts false` (tight bound, guarded by `Admissible.fixedActiveOk`). -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerVerify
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
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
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
    exact outerTiling2Mixed_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact hfa
      hheights hdeg hclaims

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
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerVerify L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHoldsGuarded.toSourceHoldsGuarded)
      (hbound A adv Q W hQ hW output)⟩

/-- **Live-`outerKeyCheck` Option B (`MixedCompact`) UNGUARDED observed/claimed soundness** under
`outerAcceptsStrict false` (`rejectInactivePreprocessed = true`, tight bound). -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict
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
                ¬ OuterTiling2MixedSourceObsHolds L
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
    exact outerTiling2Mixed_obsFn_of_fieldPlainBase L R hst hpre' hmsgs hact (hfa hrej)
      hheights hdeg hclaims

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
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHolds.toSourceHolds)
      (hbound A adv Q W hQ hW output)⟩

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
under Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_compressWrap_evalFn_of_mixed
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowCompressWrapEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn narrowCompressWrapEntry R.args value heap :=
  modules_evalFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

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
(`FixedHop::verify_root` / `FixedHop::verify_pinned`) under Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_fixedHop_evalFn_of_mixed (predKey : ByteArray)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceHolds L pre)
    {extName : String}
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ value heap, prep.EvalFn extName R.args value heap :=
  modules_evalFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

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

/-! ## Transparent `ObsFn + FieldArgsBoundedOn (2 ^ 39)` corollaries, `OuterCompiled` bridges, and
module-level lifting -/

/-- **Option B (`MixedCompact`) UNGUARDED observed/claimed soundness** directly under
`OuterCompact.outerProfileStrict false` (`rejectInactivePreprocessed := true`) and
`outerTiling2KeyCheckPinnedVk false true`. -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict {profile : String}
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
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  outerVerify_tiling2Mixed_obs_sound (balance := false)
    (by rwa [← outerProfileStrict_eq_outerTiling2Profile]) hpre L hdec hsys hk hT hRoot

/-- **124-bit Option B (`MixedCompact`) unguarded observed/claimed soundness** (polymorphic in
`balance : Bool`, with `rejectInactive := true`, Decision #7 pinned-VK + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Mixed_obs_sound_bits_124 {balance : Bool} {profile : String}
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
              ¬ OuterTiling2MixedSourceObsHolds L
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
    outerVerify_tiling2Mixed_obs_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_le_of_min_le (hbound A adv Q W hQ hW output)
      (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP) Q W)⟩

/-- **124-bit Option B (`MixedCompact`) unguarded observed/claimed soundness** under
`outerProfileStrict false`. -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 {profile : String}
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
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  outerVerify_tiling2Mixed_obs_sound_bits_124 (balance := false)
    (by rwa [← outerProfileStrict_eq_outerTiling2Profile]) hpre L hdec hsys hk hT hRoot

/-- **124-bit live-`outerKeyCheck` Option B (`MixedCompact`) UNGUARDED observed/claimed soundness**
under `outerAcceptsStrict false`. -/
theorem outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124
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
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨Pf, _, k', hP, _, hdec', hv, hcase⟩ := outerVerify_strict_hypotheses hacc hk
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
      outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-- **Option C (`SingleCircuit`) observed/claimed soundness** directly under
`OuterCompact.outerProfile false` and `OuterCompact.outerKeyCheckPinnedVk`. -/
theorem outerVerify_tiling2Single_obs_sound_of_outerCompact {profile : String}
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
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  outerVerify_tiling2Single_obs_sound (balance := false) (rejectInactive := false)
    (by rwa [outerTiling2Profile_false_false]) hpre L hdec hsys
    (by rwa [outerTiling2KeyCheckPinnedVk_false_false]) hT hRoot

/-- **124-bit Option C (`SingleCircuit`) unguarded observed/claimed soundness** (polymorphic in
`balance` and `rejectInactive`, Decision #7 pinned-VK + static `hT`/`hRoot`). -/
theorem outerVerify_tiling2Single_obs_sound_bits_124 {balance rejectInactive : Bool}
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
              ¬ OuterTiling2SingleSourceObsHolds L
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
    outerVerify_tiling2Single_obs_sound hP hpre L hdec hsys hk hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    prob_le_of_min_le (hbound A adv Q W hQ hW output)
      (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP) Q W)⟩

/-- **124-bit Option C (`SingleCircuit`) unguarded observed/claimed soundness** under
`outerProfile false` and `outerKeyCheckPinnedVk`. -/
theorem outerVerify_tiling2Single_obs_sound_of_outerCompact_bits_124 {profile : String}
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
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  outerVerify_tiling2Single_obs_sound_bits_124 (balance := false) (rejectInactive := false)
    (by rwa [outerTiling2Profile_false_false]) hpre L hdec hsys
    (by rwa [outerTiling2KeyCheckPinnedVk_false_false]) hT hRoot

/-- **124-bit live-`outerKeyCheck` Option C (`SingleCircuit`) unguarded observed/claimed soundness**
composing directly with `outerAccepts false` and `outerKeyCheck false`. -/
theorem outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124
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
                ¬ OuterTiling2SingleSourceObsHolds L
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
      outerVerify_tiling2Single_obs_sound_of_outerVerify L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    have hP2 : outerTiling2Profile false false profile = some Pf := by
      rwa [outerTiling2Profile_false_false]
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-- **Compiled EP1 `"balanced"` → Option C (`SingleCircuit`) 124-bit unguarded observed/claimed
soundness** (direct consumer form with live `outerKeyCheck`). -/
theorem verifyEp1BalancedCompiled_tiling2Single_obs_sound_bits_124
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
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [verifyEp1BalancedCompiled_eq] at h
  unfold verifyEp1BalancedSpec at h
  rw [hframe] at h
  exact outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124 L h hk hdec hsys hfixed

/-- **Route D `Ep1Bridge`-shaped 124-bit unguarded observed/claimed soundness (`E_thm`)** connecting
`verifyEp1BalancedCompiled` directly to `OuterTiling2SingleSourceObsHolds` under live
`outerKeyCheck`. -/
theorem verifyEp1BalancedCompiled_tiling2Single_obs_sound_bits_124_ep1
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
                      ¬ OuterTiling2SingleSourceObsHolds L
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
      outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124 L hacc hk hdec hsys hfixed⟩

/-- **Route D `Ep1Bridge`-shaped Decision #7 pinned-VK 124-bit unguarded observed/claimed soundness
(`E_thm`)** connecting `verifyEp1BalancedCompiled` directly to `OuterTiling2SingleSourceObsHolds`. -/
theorem verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1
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
                      ¬ OuterTiling2SingleSourceObsHolds L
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
    outerVerify_tiling2Single_obs_sound_of_outerCompact_bits_124 hP hpre L hdec hsys hk hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Strict compiled EP1 `"balanced"` → Option B (`MixedCompact`) 124-bit UNGUARDED
observed/claimed soundness** (direct consumer form with live `outerKeyCheck`). -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_bits_124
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
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [verifyEp1BalancedCompiledStrict_eq] at h
  unfold verifyEp1BalancedSpecStrict at h
  rw [hframe] at h
  exact outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124 L h hk hdec hsys hfixed

/-- **Route D `Ep1Bridge`-shaped 124-bit UNGUARDED Option B observed/claimed soundness (`E_thm`)**
connecting `verifyEp1BalancedCompiledStrict` directly to `OuterTiling2MixedSourceObsHolds` under
live `outerKeyCheck`. -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_bits_124_ep1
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
                      ¬ OuterTiling2MixedSourceObsHolds L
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
      outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124 L hacc hk hdec hsys hfixed⟩

/-- **Route D `Ep1Bridge`-shaped Decision #7 pinned-VK 124-bit UNGUARDED Option B observed/claimed
soundness (`E_thm`)** connecting `verifyEp1BalancedCompiledStrict` directly to
`OuterTiling2MixedSourceObsHolds`. -/
theorem verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1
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
                      ¬ OuterTiling2MixedSourceObsHolds L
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
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre L hdec hsys hk hT
      hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit GUARDED Option B observed/claimed soundness (`E_thm`)** for
the plain compiled verifier `verifyEp1BalancedCompiled` (`rejectInactivePreprocessed = false`). -/
theorem verifyEp1BalancedCompiled_tiling2Mixed_obs_sound_guarded_bits_124_ep1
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
                      ¬ OuterTiling2MixedSourceObsHoldsGuarded L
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
      outerVerify_tiling2Mixed_obs_sound_of_outerVerify L hacc hk hdec hsys hfixed
    rw [hP] at hP'; cases hP'
    exact ⟨Pf, hP, hv', verifyM, hcomp, fun A adv Q W hQ hW output =>
      prob_le_of_min_le (hbound A adv Q W hQ hW output)
        (oneShard_tight_bits_124 hw hsys hT (outerTiling2Profile_shards hP2) Q W)⟩

/-- Lift `OuterTiling2MixedSourceObsHolds` to `Aiur.Modules.Prepared.ObsFn` + `CallsInROM` +
`ClaimTable` + `CallsClaimed` + `FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)` for
any prepared `Aiur.Modules.Program Fp` whose `environment.source` matches `L.base.source`. -/
theorem modules_obsFn_of_tiling2Mixed {prog : Modules.Program Fp}
    (prep : Modules.Prepared prog)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {extName : String} {sel : Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn extName R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨mainT, hvalid, value, heap, calls, claimed, hobs, hrep, hrom, hct, hcc, hfb⟩ :=
    hholds R hclaims
  refine ⟨mainT, hvalid, value, heap, calls, claimed, ⟨sel, hfind, ?_⟩, hrep, hrom, hct, hcc, hfb⟩
  rw [← hname, ← hsrc]
  exact hobs

/-- Lift `OuterTiling2SingleSourceObsHolds` to `Aiur.Modules.Prepared.ObsFn` + `CallsInROM` +
`ClaimTable` + `CallsClaimed` + `FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39)` for
any prepared `Aiur.Modules.Program Fp` whose `environment.source` matches `L.base.source`. -/
theorem modules_obsFn_of_tiling2Single {prog : Modules.Program Fp}
    (prep : Modules.Prepared prog)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {extName : String} {sel : Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn extName R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨main, hvalid, value, heap, calls, claimed, hobs, hrep, hrom, hct, hcc, hfb⟩ :=
    hholds R hclaims
  refine ⟨main, hvalid, value, heap, calls, claimed, ⟨sel, hfind, ?_⟩, hrep, hrom, hct, hcc, hfb⟩
  rw [← hname, ← hsrc]
  exact hobs

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.recursionProgram` under
Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_recursion_obsFn_of_mixed
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowRecursionEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn narrowRecursionEntry R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.recursionProgram` under
Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_recursion_obsFn_of_single
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowRecursionEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn narrowRecursionEntry R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.compressWrapProgram`
(`CompressWrap::verify_root`) under Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_compressWrap_obsFn_of_mixed
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowCompressWrapEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn narrowCompressWrapEntry R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.compressWrapProgram`
(`CompressWrap::verify_root`) under Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_compressWrap_obsFn_of_single
    (prep : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {sel : Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? narrowCompressWrapEntry = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn narrowCompressWrapEntry R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`
under Option B (`MixedCompact`). -/
theorem starkShrinkNarrow_fixedHop_obsFn_of_mixed (predKey : ByteArray)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {extName : String}
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn extName R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims

/-- Observed/claimed specialization to `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`
under Option C (`SingleCircuit`). -/
theorem starkShrinkNarrow_fixedHop_obsFn_of_single (predKey : ByteArray)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (hsrc : L.base.source = prep.environment.source)
    {pre : BatchPreamble Goldilocks Digest} (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {extName : String}
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          prep.ObsFn extName R.args value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  modules_obsFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims

/-! ## Hiding (`--stark-zk`, `v6-zk`) End-to-End `LeanTiling2V1` Outer Soundness (Options B & C)

Both live fixed-trace (`outerKeyChecks true`) and Decision #7 pinned-VK
(`outerZkKeyCheckPinnedVk` + offline-certified `(hT, hRoot)`) paths for hiding `--stark-zk`
`IXSTARK6` v3 proofs, across Option C (`SingleCircuit`, unconditionally sound without
`rejectInactivePreprocessed`) and Option B (`MixedCompact`, guarded under `outerProfile true` /
`outerAccepts true` and unguarded under `outerProfileStrict true` / `outerAcceptsStrict true`),
with base polynomial, `123.7`-bit, and integer-power `123`-bit classical soundness bounds. -/

section HidingTiling2

open Cryptix.CertiFRI.P3.ZkKeyChecksSound VerifyBytesZkSingleSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer

/-- Extends `outerZkAccept_facts` with `Admissible.fixedActiveOk sys a.preamble = true` whenever
`P.rejectInactivePreprocessed = true`. -/
theorem outerZkAccept_facts_with_fixedActive {P : Profile} (hma : P.multiArity = true)
    {k₀ : ZkKey} {sys : System Goldilocks Digest}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes
      compactBytes = true) :
    let a := compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape claimsBytes
      compactBytes
    ∃ hdr : ShardHeader Goldilocks Digest, a.preamble.headers = #[hdr] ∧
      a.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs a.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs a.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys a.preamble = true) := by
  intro a
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hw hrw hml hck hks hacc
  refine ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, fun hrej => ?_⟩
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck d
  have hb := verifyBytesZkSingleOf_zkOutput (key' := KeygenZk.zkKeyWith k₀ default) hdec
    (compactZkToSingleBytes_zkKeyWith k₀ d) (fun _ : Unit => (claimsBytes, compactBytes)) ()
    hacc
  have hzo : zkSingleOf (zkOutput (KeygenZk.zkKeyWith k₀ default)
      (fun _ : Unit => (claimsBytes, compactBytes)) ()).1
      (zkOutput (KeygenZk.zkKeyWith k₀ default)
        (fun _ : Unit => (claimsBytes, compactBytes)) ()).2 = a :=
    zkSingleOf_zkOutput _ _ ()
  have hsys := zkKeyWith_toSystem hks d
  obtain ⟨-, hchk⟩ := verifyBytesZkSingleOf_singleCheck hdec hsys hb
  rw [hzo] at hchk
  have hpreChk : P.singleChecksZk (sys.withFixedCommit d) a.claims a.proof = true := by
    simp only [Profile.singleCheckZkOf, Bool.and_eq_true] at hchk
    exact hchk.1
  simp only [Profile.singleChecksZk, hrej, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpreChk
  simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit,
    zkSinglePreamble, SAttemptPrunedZk.preamble] using hpreChk.2.1

private theorem outerProfile_true_multiArity {profile : String} {P : Profile}
    (hP : outerProfile true profile = some P) : P.multiArity = true := by
  unfold outerProfile at hP
  split at hP <;> cases hP <;> rfl

private theorem outerProfileStrict_true_multiArity {profile : String} {P : Profile}
    (hP : outerProfileStrict true profile = some P) : P.multiArity = true := by
  unfold outerProfileStrict outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

private theorem outerProfileStrict_true_rejectInactive {profile : String} {P : Profile}
    (hP : outerProfileStrict true profile = some P) : P.rejectInactivePreprocessed = true := by
  unfold outerProfileStrict at hP
  cases hp : outerProfile true profile with
  | none => simp [hp] at hP
  | some P0 => simp [hp] at hP; subst hP; rfl

private theorem prob_div_rpow_123_of_123_7 {p : ℝ} {M : ℕ}
    (h : p ≤ (M : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)) :
    p ≤ (M : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  refine h.trans ?_
  have hpow : (2 : ℝ) ^ (123 : ℝ) ≤ (2 : ℝ) ^ (123.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _) hpow

private theorem outerVerify_zk_strict_checker {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAcceptsStrict true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P pre T, outerProfileStrict true profile = some P ∧ outerHidingPreset profile = some pre ∧
      fixedTraceOfBytes fixed = some T ∧ P.verifyCompactZkBytes key claims proof = true ∧
      P.zkKeyChecksSingleImported pre key T false true = true := by
  unfold outerAcceptsStrict outerProfileStrict at h
  unfold outerKeyChecks outerZkKeyCheck at hk
  simp only [↓reduceIte] at hk h
  cases hP : outerProfile true profile with
  | none => simp [hP] at h
  | some P0 =>
    simp only [hP, Option.map_some] at h
    simp only [hP] at hk
    cases hpre : outerHidingPreset profile with
    | none => simp [hpre] at hk
    | some pre =>
      cases hT : fixedTraceOfBytes fixed with
      | none => simp [hpre, hT] at hk
      | some T =>
        simp only [hpre, hT] at hk
        refine ⟨{ P0 with rejectInactivePreprocessed := true }, pre, T, ?_, rfl, rfl, h, ?_⟩
        · unfold outerProfileStrict; simp [hP]
        · simpa [zkKeyChecksSingleImported_withRejectInactive] using hk

private theorem outerVerify_zk_tiling2Single_obs_sound_of_check {Pf : Profile} {pre : HidingPreset}
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hma : Pf.multiArity = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  intro R hclaims
  exact outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Single_sound_of_check {Pf : Profile} {pre : HidingPreset}
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hma : Pf.multiArity = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_check L hma hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2SingleSourceObsHolds.toSourceHolds)
      (hbound A adv Q hQ output)⟩

private theorem outerVerify_zk_tiling2Single_obs_sound_of_check_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  intro N NT
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    outerZkSoundImportedBits_123_7_of_check hS1 hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  intro R hclaims
  exact outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Single_sound_of_check_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_check_bits_123_7 L hma hS1 hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2SingleSourceObsHolds.toSourceHolds)
      (hbound A adv Q hQ output)⟩

private theorem outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  intro hfa R hclaims
  exact outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact hfa
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Mixed_sound_of_check_guarded {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded L hma hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHoldsGuarded.toSourceHoldsGuarded)
      (hbound A adv Q hQ output)⟩

private theorem outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  intro N NT
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    outerZkSoundImportedBits_123_7_of_check hS1 hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  intro hfa R hclaims
  exact outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact hfa
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Mixed_sound_of_check_guarded_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded_bits_123_7 L hma hS1 hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHoldsGuarded.toSourceHoldsGuarded)
      (hbound A adv Q hQ output)⟩

private theorem outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hrej : Pf.rejectInactivePreprocessed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg, hfa⟩ :=
    outerZkAccept_facts_with_fixedActive hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  have hfa' : Admissible.fixedActiveOk sys
      (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
        (output out.1.2).1 (output out.1.2).2).preamble = true := by
    simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit] using hfa hrej
  intro R hclaims
  exact outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact hfa'
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Mixed_sound_of_check_strict {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hrej : Pf.rejectInactivePreprocessed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict L hma hrej hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHolds.toSourceHolds)
      (hbound A adv Q hQ output)⟩

private theorem outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hrej : Pf.rejectInactivePreprocessed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  intro N NT
  obtain ⟨kH, sysH, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hkH : kH = key := Option.some.inj (hH.hdec.symm.trans hdec)
  subst kH
  have hsH : sysH = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sysH
  obtain ⟨k', sys', hd', hs', -, -, verifyM, hcomp, hbound⟩ :=
    outerZkSoundImportedBits_123_7_of_check hS1 hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key :=
    zkKeyWith_eq_self hH.hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hH.hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hH.hroot default
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg, hfa⟩ :=
    outerZkAccept_facts_with_fixedActive hma hH.hw hH.hrw hH.hml hck0 hks0 hv
  have hfa' : Admissible.fixedActiveOk sys
      (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
        (output out.1.2).1 (output out.1.2).2).preamble = true := by
    simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit] using hfa hrej
  intro R hclaims
  exact outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk L R hst hpre' hmsgs hact hfa'
    hheights hdeg hclaims

private theorem outerVerify_zk_tiling2Mixed_sound_of_check_strict_bits_123_7 {Pf : Profile}
    {pre : HidingPreset} {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hma : Pf.multiArity = true) (hS1 : Pf.bounds.shards = 1)
    (hrej : Pf.rejectInactivePreprocessed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict_bits_123_7 L hma hS1 hrej hdec hsys hchk
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_mono_weaken (fun _ => OuterTiling2MixedSourceObsHolds.toSourceHolds)
      (hbound A adv Q hQ output)⟩

/-! ### Hiding (`--stark-zk`) Option C (`SingleCircuit`, unguarded) -/

/-- **Hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness under
`OuterCompact.outerProfile true` and `OuterCompact.outerZkKeyCheckPinnedVk`** (Decision #7
pinned-VK + offline `(hT, hRoot)`). -/
theorem outerVerify_zk_tiling2Single_sound_of_outerCompact {profile : String} {Pf : Profile}
    (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Single_sound_of_check L (outerProfile_true_multiArity hP) hdec hsys
    hchk

/-- **`123.7`-bit hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
(pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7 {profile : String}
    {Pf : Profile} (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Single_sound_of_check_bits_123_7 L (outerProfile_true_multiArity hP)
    (outerProfile_shards_eq_one hP) hdec hsys hchk

/-- **`123`-bit hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
(pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123 {profile : String}
    {Pf : Profile} (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7 hP L hk hdec hsys hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
composing directly with `outerAccepts true` + `outerZkKeyCheckPinnedVk` (`BatchVerifier.checkOuter`
with `fixed.isEmpty`), at `123.7` bits. -/
theorem outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAccepts at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_of_check_bits_123_7 L (outerProfile_true_multiArity hP)
      (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
composing directly with `outerAccepts true` + `outerZkKeyCheckPinnedVk`, at `123` bits. -/
theorem outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
composing directly with `outerAccepts true` + `outerKeyChecks true` (no offline `hT`/`hRoot`
needed!), base polynomial bound. -/
theorem outerVerify_zk_tiling2Single_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_of_check L (outerProfile_true_multiArity hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded
soundness** composing directly with `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_of_check_bits_123_7 L (outerProfile_true_multiArity hP)
      (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded soundness**
composing directly with `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7 L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-! ### Hiding (`--stark-zk`) Option B (`MixedCompact`, guarded & strict unguarded) -/

/-- **Hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness under `outerProfile true`**
and `outerZkKeyCheckPinnedVk` (Decision #7 pinned-VK + offline `(hT, hRoot)`). -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerCompact {profile : String} {Pf : Profile}
    (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Mixed_sound_of_check_guarded L (outerProfile_true_multiArity hP)
    hdec hsys hchk

/-- **Hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness under
`outerProfileStrict true`** (`rejectInactivePreprocessed := true`) and `outerZkKeyCheckPinnedVk`
(Decision #7 pinned-VK + offline `(hT, hRoot)`). -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict {profile : String} {Pf : Profile}
    (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hPeq : Pf = { P0 with rejectInactivePreprocessed := true } := by
    unfold outerProfileStrict at hP
    simp only [hP0, Option.map_some, Option.some.injEq] at hP
    exact hP.symm
  have hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true := by
    rw [hPeq]
    simpa [zkKeyChecksSingleImported_withRejectInactive] using hchk0
  exact outerVerify_zk_tiling2Mixed_sound_of_check_strict L
    (outerProfileStrict_true_multiArity hP) (outerProfileStrict_true_rejectInactive hP)
    hdec hsys hchk

/-- **`123.7`-bit hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness under
`outerProfileStrict true`** (pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7 {profile : String}
    {Pf : Profile} (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hPeq : Pf = { P0 with rejectInactivePreprocessed := true } := by
    unfold outerProfileStrict at hP
    simp only [hP0, Option.map_some, Option.some.injEq] at hP
    exact hP.symm
  have hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true := by
    rw [hPeq]
    simpa [zkKeyChecksSingleImported_withRejectInactive] using hchk0
  exact outerVerify_zk_tiling2Mixed_sound_of_check_strict_bits_123_7 L
    (outerProfileStrict_true_multiArity hP) (outerProfileStrict_shards_eq_one hP)
    (outerProfileStrict_true_rejectInactive hP) hdec hsys hchk

/-- **`123`-bit hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness under
`outerProfileStrict true`** (pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123 {profile : String}
    {Pf : Profile} (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7 hP L hk hdec hsys hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness** composing
`outerAccepts true` + `outerZkKeyCheckPinnedVk` at `123.7` bits. -/
theorem outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAccepts at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_check_guarded_bits_123_7 L
      (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness** at `123` bits. -/
theorem outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness** composing
`outerAcceptsStrict true` + `outerZkKeyCheckPinnedVk` at `123.7` bits. -/
theorem outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨P0, _, hP0, -, _⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  let Pf : Profile := { P0 with rejectInactivePreprocessed := true }
  have hP : outerProfileStrict true profile = some Pf := by
    unfold outerProfileStrict; simp [hP0, Pf]
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAcceptsStrict at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7 hP L hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness** at `123` bits. -/
theorem outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness** composing
`outerAccepts true` + `outerKeyChecks true`, base bound. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_check_guarded L (outerProfile_true_multiArity hP)
      hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness**
composing `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_check_guarded_bits_123_7 L
      (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded soundness**
composing `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7 L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness**
composing `outerAcceptsStrict true` + `outerKeyChecks true`, base bound. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_strict_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_check_strict L
      (outerProfileStrict_true_multiArity hP) (outerProfileStrict_true_rejectInactive hP)
      hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED
soundness** composing `outerAcceptsStrict true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_strict_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_check_strict_bits_123_7 L
      (outerProfileStrict_true_multiArity hP) (outerProfileStrict_shards_eq_one hP)
      (outerProfileStrict_true_rejectInactive hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED soundness**
composing `outerAcceptsStrict true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7 L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-! ### Hiding (`--stark-zk`) `ObsFn + FieldArgsBoundedOn (2 ^ 39)` Option C (`SingleCircuit`, unguarded) -/

/-- **Hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed soundness** under
`OuterCompact.outerProfile true` and `OuterCompact.outerZkKeyCheckPinnedVk`. -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerCompact {profile : String} {Pf : Profile}
    (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Single_obs_sound_of_check L (outerProfile_true_multiArity hP) hdec
    hsys hchk

/-- **`123.7`-bit hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed
soundness** (pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerCompact_bits_123_7 {profile : String}
    {Pf : Profile} (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Single_obs_sound_of_check_bits_123_7 L
    (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk

/-- **`123`-bit hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed
soundness** (pinned-VK profile form). -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerCompact_bits_123 {profile : String}
    {Pf : Profile} (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_outerCompact_bits_123_7 hP L hk hdec hsys hT hRoot
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed
soundness** composing directly with `outerAccepts true` + `outerZkKeyCheckPinnedVk`, at
`123.7` bits. -/
theorem outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAccepts at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_check_bits_123_7 L
      (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed
soundness** at `123` bits. -/
theorem outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded observed/claimed
soundness** composing directly with `outerAccepts true` + `outerKeyChecks true`, base bound. -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_check L (outerProfile_true_multiArity hP) hdec hsys
      hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded
observed/claimed soundness** composing directly with `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_check_bits_123_7 L (outerProfile_true_multiArity hP)
      (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option C (`SingleCircuit`) unguarded
observed/claimed soundness** composing directly with `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2SingleSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7 L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-! ### Hiding (`--stark-zk`) `ObsFn + FieldArgsBoundedOn (2 ^ 39)` Option B (`MixedCompact`,
guarded & strict unguarded) -/

/-- **Hiding (`--stark-zk`) Option B (`MixedCompact`) guarded observed/claimed soundness** under
`outerProfile true` and `outerZkKeyCheckPinnedVk`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompact {profile : String} {Pf : Profile}
    (hP : outerProfile true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf', _, hP', -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  rw [hP] at hP'; cases hP'
  exact outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded L (outerProfile_true_multiArity hP)
    hdec hsys hchk

/-- **Hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed soundness** under
`outerProfileStrict true` and `outerZkKeyCheckPinnedVk`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict {profile : String}
    {Pf : Profile} (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hPeq : Pf = { P0 with rejectInactivePreprocessed := true } := by
    unfold outerProfileStrict at hP
    simp only [hP0, Option.map_some, Option.some.injEq] at hP
    exact hP.symm
  have hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true := by
    rw [hPeq]
    simpa [zkKeyChecksSingleImported_withRejectInactive] using hchk0
  exact outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict L
    (outerProfileStrict_true_multiArity hP) (outerProfileStrict_true_rejectInactive hP)
    hdec hsys hchk

/-- **`123.7`-bit hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed
soundness** under `outerProfileStrict true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123_7 {profile : String}
    {Pf : Profile} (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hPeq : Pf = { P0 with rejectInactivePreprocessed := true } := by
    unfold outerProfileStrict at hP
    simp only [hP0, Option.map_some, Option.some.injEq] at hP
    exact hP.symm
  have hchk : Pf.zkKeyChecksSingleImported pre vkBytes T false true = true := by
    rw [hPeq]
    simpa [zkKeyChecksSingleImported_withRejectInactive] using hchk0
  exact outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict_bits_123_7 L
    (outerProfileStrict_true_multiArity hP) (outerProfileStrict_shards_eq_one hP)
    (outerProfileStrict_true_rejectInactive hP) hdec hsys hchk

/-- **`123`-bit hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed
soundness** under `outerProfileStrict true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123 {profile : String}
    {Pf : Profile} (hP : outerProfileStrict true profile = some Pf)
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123_7 hP L hk hdec hsys hT
      hRoot
  exact ⟨verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) guarded observed/claimed soundness**
at `123.7` bits. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_pinnedVk_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAccepts at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded_bits_123_7 L
      (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) guarded observed/claimed soundness**
at `123` bits. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_pinnedVk_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVk_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed
soundness** composing `outerAcceptsStrict true` + `outerZkKeyCheckPinnedVk` at `123.7` bits. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨P0, _, hP0, -, _⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  let Pf : Profile := { P0 with rejectInactivePreprocessed := true }
  have hP : outerProfileStrict true profile = some Pf := by
    unfold outerProfileStrict; simp [hP0, Pf]
  have hv : Pf.verifyCompactZkBytes vkBytes claims proof = true := by
    unfold outerAcceptsStrict at hacc
    simpa [hP] using hacc
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123_7 hP L hk hdec hsys hT
      hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **Pinned-VK hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed
soundness** at `123` bits. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123
    {profile : String} {vkBytes claims proof : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7 L hacc hk hdec hsys hT hRoot
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded observed/claimed
soundness** composing `outerAccepts true` + `outerKeyChecks true`, base bound. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded L (outerProfile_true_multiArity hP)
      hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded
observed/claimed soundness** composing `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_guarded_bits_123_7 L
      (outerProfile_true_multiArity hP) (outerProfile_shards_eq_one hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) guarded
observed/claimed soundness** composing `outerAccepts true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAccepts true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHoldsGuarded L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify_bits_123_7 L hacc hk hdec hsys hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

/-- **Live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED observed/claimed
soundness** composing `outerAcceptsStrict true` + `outerKeyChecks true`, base bound. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_strict_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict L
      (outerProfileStrict_true_multiArity hP) (outerProfileStrict_true_rejectInactive hP)
      hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123.7`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED
observed/claimed soundness** composing `outerAcceptsStrict true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨Pf, _, T', hP, -, hT', hv, hchk⟩ := outerVerify_zk_strict_checker hacc hk
  rw [hfixed] at hT'; cases hT'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_check_strict_bits_123_7 L
      (outerProfileStrict_true_multiArity hP) (outerProfileStrict_shards_eq_one hP)
      (outerProfileStrict_true_rejectInactive hP) hdec hsys hchk
  exact ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩

/-- **`123`-bit live-`fixed` hiding (`--stark-zk`) Option B (`MixedCompact`) UNGUARDED
observed/claimed soundness** composing `outerAcceptsStrict true` + `outerKeyChecks true`. -/
theorem outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123
    {profile : String} {vkBytes claims proof fixed : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerKeyChecks true profile vkBytes fixed = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytes claims proof = true ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceObsHolds L
                  (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨Pf, hP, hv, verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7 L hacc hk hdec hsys
      hfixed
  exact ⟨Pf, hP, hv, verifyM, hcomp, fun A adv Q hQ output =>
    prob_div_rpow_123_of_123_7 (hbound A adv Q hQ output)⟩

end HidingTiling2

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.outerAccept_facts_with_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

/-- info: 'Ix.Cert.ProgramBridge.outerZkAccept_facts_with_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZkAccept_facts_with_fixedActive

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerCompact

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerVerify

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerCompact

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerify

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7

/-! ## Outer claim validation → `batchClaimsFp` / `requestClaimRows` bridges

Connects the runtime claim validators in `Ix.Cert.MultiStark.OuterCompact`
(`outerClaimOkTiling2Checked`, `tiling2EncodeClaims`, `outerClaimOk`, `outerClaimOkWide`,
`outerClaimOkTiling2`) and accepting compact transparent/hiding verifiers directly to
`batchClaimsFp pre = requestClaimRows S idOf root` (the exact `hclaims` hypothesis required by
`OuterTiling2{Single,Mixed}Source{Obs}Holds` and `starkShrinkNarrow_*`). -/

section OuterClaimBridges

open Cryptix.CertiFRI.P3.CompactZkTransfer Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

/-- Mapping `Nat.cast : Nat → Fp` across `OuterCompact.splitChunksAux` coincides identically with
`Aiur.Tiling.Part.chunksOf` on the mapped payload. -/
theorem splitChunksAux_map_eq_chunksOf (per : Nat) :
    ∀ (fuel : Nat) (args : List Nat),
      (splitChunksAux per fuel args).map (List.map (Nat.cast : Nat → Fp)) =
        Part.chunksOf per fuel (args.map (Nat.cast : Nat → Fp))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, a :: tl => by
    simp only [splitChunksAux, Part.chunksOf, List.map_cons, List.cons.injEq]
    constructor
    · rw [← List.map_cons (f := (Nat.cast : Nat → Fp)), List.map_take]
    · rw [← List.map_cons (f := (Nat.cast : Nat → Fp)), ← List.map_drop,
        splitChunksAux_map_eq_chunksOf per fuel]

/-- Static agreement between a pinned `OuterCompact.Tiling2ClaimSpec` (`spec`) and a sharded
`LeanTiling2V1` layout `(S, idOf)` at entry channel `entry` and payload length `payloadLen`:
* `spec.shardWidth = S.width`, and the unchunked-vs-chunked mode agrees with `Part.request`
  (`spec.requestTemplate.size = 1 ↔ payloadLen < S.width`);
* unchunked: bus lookup `((Bridge.CALL : Fp), (idOf entry : Fp)) = some (code, lane)` with
  `tmpl[0] = code` and `tmpl.size = if lane then 4 else S.width`;
* chunked: every chunk `c < spec.requestTemplate.size` has bus lookup
  `((Bridge.CALL : Fp), chunkSub false (idOf entry : Fp) c) = some (tmpl_c[0], false)` and
  `tmpl_c[1] = 0` (matching `Part.request`'s `key = 0`). -/
def Tiling2ClaimSpecMatches (S : Periodic.Sharded Fp) (idOf : String → Nat)
    (entry : String) (payloadLen : Nat) (spec : Tiling2ClaimSpec) : Prop :=
  spec.shardWidth = S.width ∧
  (spec.requestTemplate.size = 1 ↔ payloadLen < S.width) ∧
  (spec.requestTemplate.size = 1 →
    ∃ code lane,
      S.buses.lookup ((Bridge.CALL : Fp), (idOf entry : Fp)) = some (code, lane) ∧
      (spec.requestTemplate.getD 0 #[]).getD 0 0 = code ∧
      (spec.requestTemplate.getD 0 #[]).size = (if lane then 4 else S.width)) ∧
  (spec.requestTemplate.size ≠ 1 →
    ∀ c, (hc : c < spec.requestTemplate.size) →
      S.buses.lookup ((Bridge.CALL : Fp), chunkSub false (idOf entry : Fp) c) =
        some (spec.requestTemplate[c].getD 0 0, false) ∧
      spec.requestTemplate[c].getD 1 0 = 0)

/-- **Exact row-for-row equality between `OuterCompact.tiling2EncodeClaims` and
`requestClaimRows S idOf root`**: holds for both unchunked (`args.length < S.width`) and chunked
(`4 ≤ S.width ≤ args.length`) layouts whenever `Tiling2ClaimSpecMatches` holds and `root`'s
payload words match `args.map Nat.cast`. -/
theorem tiling2EncodeClaims_eq_requestClaimRows
    {S : Periodic.Sharded Fp} {idOf : String → Nat} {root : Aiur.Circuit.Message Fp}
    {spec : Tiling2ClaimSpec} {args : List Nat} {rows : Array (Array Nat)}
    (henc : tiling2EncodeClaims spec args = some rows)
    (hmatch : Tiling2ClaimSpecMatches S idOf root.channel args.length spec)
    (hpayload : root.args.flatMap WireValue.words ++ root.result.words =
      args.map (Nat.cast : Nat → Fp)) :
    rows.toList.map (fun r => r.toList.map (Nat.cast : Nat → Fp)) =
      requestClaimRows S idOf root := by
  obtain ⟨hW, hmode, h1bus, hcbus⟩ := hmatch
  obtain ⟨hpos, hcase⟩ := tiling2EncodeClaims_spec henc
  have hplen : (root.args.flatMap WireValue.words ++ root.result.words).length = args.length := by
    rw [hpayload, List.length_map]
  rcases hcase with ⟨hsz1, hlt, hge, rfl⟩ | ⟨hnot1, hW4, -, hceq, -, rfl⟩
  · -- Unchunked 1-row layout
    have hltW : (root.args.flatMap WireValue.words ++ root.result.words).length + 1 ≤ S.width := by
      omega
    obtain ⟨code, lane, hlook, hcode, htsize⟩ := h1bus hsz1
    unfold requestClaimRows Part.request Bridge.encode
    simp only [hltW, ↓reduceIte, List.isEmpty_nil, Part.tuple, Periodic.Sharded.encode2, hlook]
    rw [hcode, htsize]
    simp [hpayload]
  · -- Chunked multi-row layout (`2..=4` rows)
    have hnsz1 : spec.requestTemplate.size ≠ 1 := by
      intro hsz1
      exact hnot1 ⟨hsz1, hW ▸ hmode.mp hsz1⟩
    have hgeW : ¬ ((root.args.flatMap WireValue.words ++ root.result.words).length + 1 ≤ S.width) := by
      intro hle
      have hlt : args.length < S.width := by omega
      exact hnsz1 (hmode.mpr hlt)
    have hper : 0 < S.width - 2 := by omega
    set chunks := splitChunksAux (spec.shardWidth - 2) (args.length + 1) args
    have hchunks_eq :
        Part.chunksOf (S.width - 2)
            (root.args.flatMap WireValue.words ++ root.result.words).length
            (root.args.flatMap WireValue.words ++ root.result.words) =
          chunks.map (List.map (Nat.cast : Nat → Fp)) := by
      rw [hpayload, List.length_map, ← splitChunksAux_map_eq_chunksOf (S.width - 2) args.length args,
        hW.symm]
      congr 1
      exact splitChunksAux_fuel_eq (hW ▸ hper) le_rfl (Nat.le_succ _)
    have hchunks_ne : (chunks.map (List.map (Nat.cast : Nat → Fp))).isEmpty = false := by
      cases hcl : chunks with
      | nil =>
        have : chunks.length = 0 := by simp [hcl]
        omega
      | cons _ _ => rfl
    have hromF : ((Bridge.CALL : Fp) == 2) = false := by decide
    unfold requestClaimRows Part.request Bridge.encode
    simp only [hgeW, ↓reduceIte, hchunks_eq, hchunks_ne, Bool.false_eq_true, List.length_map, hceq]
    apply List.ext_getElem
    · simp [hceq]
    · intro c hc1 hc2
      have hc : c < spec.requestTemplate.size := by simpa [hceq] using hc1
      have hc_ch : c < chunks.length := hceq.symm ▸ hc
      obtain ⟨hlook, hkey0⟩ := hcbus hnsz1 c hc
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList,
        Array.getElem_map, Array.getElem_zip, Part.chunkTuple, Part.rom, hromF,
        Periodic.Sharded.encode2, hlook]
      have hgetD : (chunks.map (List.map (Nat.cast : Nat → Fp))).getD c [] =
          chunks[c].map (Nat.cast : Nat → Fp) := by
        simp [List.getD_eq_getElem?_getD, hc_ch]
      rw [hgetD]
      have hpad : spec.shardWidth - 2 - chunks[c].length =
          S.width - 1 - (chunks[c].length + 1) := by omega
      simp [hkey0, hpad]

/-- Acceptance by `Profile.verifyCompactSingleBytesOf` + `decodeClaims claimsBytes = some decoded`
implies `batchClaimsFp` of `compactSingleOf` equals `decoded` lifted via `Goldilocks.toZMod`. -/
theorem batchClaimsFp_compactSingleOf_of_verifyCompactSingleBytesOf
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {claimsBytes compactBytes : ByteArray} {decoded : Array (Array Goldilocks)}
    (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes = true)
    (hdecC : decodeClaims claimsBytes = some decoded) :
    batchClaimsFp (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble =
      decoded.toList.map fun r => r.toList.map Goldilocks.toZMod := by
  unfold Profile.verifyCompactSingleBytesOf at hacc
  split at hacc
  · exact absurd hacc Bool.false_ne_true
  · rw [hdecK] at hacc
    cases hsys : (keyWith k d).toSystem with
    | none => simp [hsys] at hacc
    | some sys =>
      simp only [hsys] at hacc
      split at hacc
      · exact absurd hacc Bool.false_ne_true
      · rw [hdecC, compactShape_keyWith] at hacc
        cases hp : decodeCompactV6 (keyWith k default).compactShape compactBytes with
        | none => simp [hp] at hacc
        | some p =>
          unfold batchClaimsFp compactSingleOf
          simp [hdecC, hp, SAttemptPruned.preamble]
          rfl

/-- Acceptance by `Profile.verifyCompactZkBytesOf` + `decodeClaims claimsBytes = some decoded`
implies `batchClaimsFp` of `compactZkSingleOf` equals `decoded` lifted via `Goldilocks.toZMod`. -/
theorem batchClaimsFp_compactZkSingleOf_of_verifyCompactZkBytesOf
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
    {claimsBytes compactBytes : ByteArray} {decoded : Array (Array Goldilocks)}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) claimsBytes compactBytes = true)
    (hdecC : decodeClaims claimsBytes = some decoded) :
    batchClaimsFp (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
      claimsBytes compactBytes).preamble =
      decoded.toList.map fun r => r.toList.map Goldilocks.toZMod := by
  have hdecK := decodeZkKey_zkKeyWith hw hrw hml hck d
  obtain ⟨k', pb, hk', hcb, -⟩ := Profile.verifyCompactZkBytesOf_eq_true hacc
  rw [hdecK] at hk'
  cases hk'
  have hcb' : compactZkToSingleBytes (KeygenZk.zkKeyWith k default) compactBytes = some pb := by
    rwa [← compactZkToSingleBytes_zkKeyWith k d]
  unfold compactZkToSingleBytes at hcb'
  cases hp : decodeCompactV6Zk (KeygenZk.zkKeyWith k default).compactShape compactBytes with
  | none => simp [hp] at hcb'
  | some p =>
    simp only [hp] at hcb'
    by_cases hwire : zkSingleWireOk p = true
    · unfold batchClaimsFp compactZkSingleOf
      simp [hdecC, hp, hwire, SAttemptPrunedZk.preamble]
      rfl
    · simp [hwire] at hcb'

private theorem decoded_map_toZMod_eq_natCast {decoded : Array (Array Goldilocks)}
    {expectedRows : Array (Array Nat)}
    (heq : decoded.map (fun r => r.map fun x => x.val.toNat) = expectedRows) :
    decoded.toList.map (fun r => r.toList.map Goldilocks.toZMod) =
      expectedRows.toList.map (fun r => r.toList.map (Nat.cast : Nat → Fp)) := by
  rw [← heq]
  simp only [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Array.toList_map, List.map_map]
  rfl

/-- **Transparent end-to-end claim bridge (`outerClaimOkTiling2Checked` → `requestClaimRows`)**:
connects `outerClaimOkTiling2Checked = true` (`1..=8` hops, chunked or unchunked), accepting
`Profile.verifyCompactSingleBytesOf`, and static `Tiling2ClaimSpecMatches` directly to
`HopChainValid` and `batchClaimsFp (compactSingleOf ...).preamble = requestClaimRows S idOf root`. -/
theorem batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {S : Periodic.Sharded Fp} {idOf : String → Nat} {root : Aiur.Circuit.Message Fp}
    {spec : Tiling2ClaimSpec} {statementRoot : Bool} {hopPins : List OuterHopPin}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec statementRoot hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches S idOf root.channel 16 spec) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    (hopPins ≠ [] → statementRoot = true) ∧
    ∃ effVk effStmt expectedArgs,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      expectedArgs = (if statementRoot then compressWrapStatementArgs effVk effStmt
        else digestWords effVk ++ digestWords effStmt) ∧
      expectedArgs.length = 16 ∧
      (∀ w ∈ expectedArgs, w < Goldilocks.order) ∧
      (root.args.flatMap WireValue.words ++ root.result.words = expectedArgs.map (Nat.cast : Nat → Fp) →
        batchClaimsFp (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble =
          requestClaimRows S idOf root) := by
  obtain ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, expectedRows, decoded,
    hchain, hargsEq, hlen, hlt, henc, hdecC, hrowsEq⟩ := outerClaimOkTiling2Checked_spec hclaim
  refine ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, hchain, hargsEq, hlen, hlt,
    fun hpayload => ?_⟩
  rw [batchClaimsFp_compactSingleOf_of_verifyCompactSingleBytesOf hdecK hacc hdecC,
    decoded_map_toZMod_eq_natCast hrowsEq]
  exact tiling2EncodeClaims_eq_requestClaimRows henc (hlen ▸ hmatch) hpayload

/-- **Hiding (`--stark-zk`) end-to-end claim bridge (`outerClaimOkTiling2Checked` →
`requestClaimRows`)**: connects `outerClaimOkTiling2Checked = true` (`1..=8` hops, chunked or
unchunked), accepting `Profile.verifyCompactZkBytesOf`, and static `Tiling2ClaimSpecMatches`
directly to `HopChainValid` and
`batchClaimsFp (compactZkSingleOf ...).preamble = requestClaimRows S idOf root`. -/
theorem batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
    {S : Periodic.Sharded Fp} {idOf : String → Nat} {root : Aiur.Circuit.Message Fp}
    {spec : Tiling2ClaimSpec} {statementRoot : Bool} {hopPins : List OuterHopPin}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec statementRoot hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches S idOf root.channel 16 spec) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    (hopPins ≠ [] → statementRoot = true) ∧
    ∃ effVk effStmt expectedArgs,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      expectedArgs = (if statementRoot then compressWrapStatementArgs effVk effStmt
        else digestWords effVk ++ digestWords effStmt) ∧
      expectedArgs.length = 16 ∧
      (∀ w ∈ expectedArgs, w < Goldilocks.order) ∧
      (root.args.flatMap WireValue.words ++ root.result.words = expectedArgs.map (Nat.cast : Nat → Fp) →
        batchClaimsFp (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
          claimsBytes compactBytes).preamble =
          requestClaimRows S idOf root) := by
  obtain ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, expectedRows, decoded,
    hchain, hargsEq, hlen, hlt, henc, hdecC, hrowsEq⟩ := outerClaimOkTiling2Checked_spec hclaim
  refine ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, hchain, hargsEq, hlen, hlt,
    fun hpayload => ?_⟩
  rw [batchClaimsFp_compactZkSingleOf_of_verifyCompactZkBytesOf hw hrw hml hck hacc hdecC,
    decoded_map_toZMod_eq_natCast hrowsEq]
  exact tiling2EncodeClaims_eq_requestClaimRows henc (hlen ▸ hmatch) hpayload

/-- **3-argument `outerClaimOk` bridge (transparent)**: connects `outerClaimOk = true` +
`verifyCompactSingleBytesOf = true` directly to `batchClaimsFp` of `compactSingleOf` in both the
wide single-claim branch and the 1-hop chunked `LeanTiling2V1` multi-claim branch. -/
theorem batchClaimsFp_of_outerClaimOk_single
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOk claimsBytes innerVk stmt = true) :
    let claimsFp := batchClaimsFp
      (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ((∃ c : Array Goldilocks,
        claimsFp = [c.toList.map Goldilocks.toZMod] ∧
        (c.size = 18 ∨ c.size = 19) ∧
        (c.getD 0 (Goldilocks.ofNat 0)).val.toNat = 1 ∧
        ((c.extract 2 18).toList.map fun x => x.val.toNat) =
          digestWords innerVk ++ digestWords stmt) ∨
     (∃ (cs : Array (Array Goldilocks)) (words : List Nat),
        claimsFp = cs.toList.map (fun r => r.toList.map Goldilocks.toZMod) ∧
        tiling2ChunkedPayloadWords cs = some words ∧
        16 ≤ words.length ∧
        words.take 16 = digestWords innerVk ++ digestWords stmt ∧
        (∀ w ∈ words.drop 16, w = 0))) := by
  rcases outerClaimOk_spec hclaim with ⟨c, -, hwide⟩ | ⟨cs, -, -, ht2⟩
  · obtain ⟨hvk, hst, c', hdec, hsz, h0, hargs⟩ := outerClaimOkWide_spec hwide
    refine ⟨hvk, hst, Or.inl ⟨c', ?_, hsz, h0, hargs⟩⟩
    rw [batchClaimsFp_compactSingleOf_of_verifyCompactSingleBytesOf hdecK hacc hdec]
    rfl
  · obtain ⟨hvk, hst, cs', words, hdec, hpl, hlen, htake, hdrop⟩ := outerClaimOkTiling2_spec ht2
    refine ⟨hvk, hst, Or.inr ⟨cs', words, ?_, hpl, hlen, htake, hdrop⟩⟩
    exact batchClaimsFp_compactSingleOf_of_verifyCompactSingleBytesOf hdecK hacc hdec

/-- **3-argument `outerClaimOk` bridge (hiding `--stark-zk`)**: connects `outerClaimOk = true` +
`verifyCompactZkBytesOf = true` directly to `batchClaimsFp` of `compactZkSingleOf`. -/
theorem batchClaimsFp_of_outerClaimOk_zk
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOk claimsBytes innerVk stmt = true) :
    let claimsFp := batchClaimsFp
      (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape claimsBytes compactBytes).preamble
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ((∃ c : Array Goldilocks,
        claimsFp = [c.toList.map Goldilocks.toZMod] ∧
        (c.size = 18 ∨ c.size = 19) ∧
        (c.getD 0 (Goldilocks.ofNat 0)).val.toNat = 1 ∧
        ((c.extract 2 18).toList.map fun x => x.val.toNat) =
          digestWords innerVk ++ digestWords stmt) ∨
     (∃ (cs : Array (Array Goldilocks)) (words : List Nat),
        claimsFp = cs.toList.map (fun r => r.toList.map Goldilocks.toZMod) ∧
        tiling2ChunkedPayloadWords cs = some words ∧
        16 ≤ words.length ∧
        words.take 16 = digestWords innerVk ++ digestWords stmt ∧
        (∀ w ∈ words.drop 16, w = 0))) := by
  rcases outerClaimOk_spec hclaim with ⟨c, -, hwide⟩ | ⟨cs, -, -, ht2⟩
  · obtain ⟨hvk, hst, c', hdec, hsz, h0, hargs⟩ := outerClaimOkWide_spec hwide
    refine ⟨hvk, hst, Or.inl ⟨c', ?_, hsz, h0, hargs⟩⟩
    rw [batchClaimsFp_compactZkSingleOf_of_verifyCompactZkBytesOf hw hrw hml hck hacc hdec]
    rfl
  · obtain ⟨hvk, hst, cs', words, hdec, hpl, hlen, htake, hdrop⟩ := outerClaimOkTiling2_spec ht2
    refine ⟨hvk, hst, Or.inr ⟨cs', words, ?_, hpl, hlen, htake, hdrop⟩⟩
    exact batchClaimsFp_compactZkSingleOf_of_verifyCompactZkBytesOf hw hrw hml hck hacc hdec

end OuterClaimBridges

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_compressWrap_obsFn_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_compressWrap_obsFn_of_mixed

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_obsFn_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_fixedHop_obsFn_of_mixed

/-- info: 'Ix.Cert.ProgramBridge.batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single

/-- info: 'Ix.Cert.ProgramBridge.batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk

/-- info: 'Ix.Cert.ProgramBridge.batchClaimsFp_of_outerClaimOk_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_of_outerClaimOk_single

/-- info: 'Ix.Cert.ProgramBridge.batchClaimsFp_of_outerClaimOk_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_of_outerClaimOk_zk

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_obs_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_obs_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_obsFn_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_recursion_obsFn_of_single

/-- info: 'Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_obsFn_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkShrinkNarrow_recursion_obsFn_of_mixed

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123

end Ix.Cert.ProgramBridge
