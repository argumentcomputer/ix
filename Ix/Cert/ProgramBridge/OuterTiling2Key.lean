import Ix.Cert.ProgramBridge.OuterKey
import Ix.Cert.ProgramBridge.OuterTiling2Digest
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.MultiStark.OuterSound
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleBaseTight
import CryptixProofs.CertiFRI.P3.CompactSingleLb5
import CryptixProofs.CertiFRI.P3.KeyChecks
import MultiStark.StarkShrinkNarrow

set_option autoImplicit false

/-! # Pinned-VK key checks, integer-balance compact soundness, and shrinker VK metadata for `LeanTiling2V1`

Connects the Decision #7 pinned-VK structural outer key checks (`OuterCompact.outerKeyCheckPinnedVk`
and the integer-balance / `rejectInactivePreprocessed` variants `outerTiling2KeyCheckPinnedVk`) to
CertiFRI's compact single-proof soundness theorems under the static pinned-VK fixed-trace root
hypothesis `hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`:

* `outerTiling2Profile`: outer compact `Profile` with configurable `statementChecks` (`balance`)
  and `rejectInactivePreprocessed` (`rejectInactive`), agreeing literally with
  `OuterCompact.outerProfile false` at `balance = false, rejectInactive = false`.
* `outerTiling2KeyCheckPinnedVk`: structural, wire, admissibility, numeric-bound, preset,
  fixed-trace metadata, optional integer-balance (`Model.balanceKeyOk`), and gate checks on a
  compact pinned verifying key WITHOUT live pure-Lean `FixedKeygen.fixedRoot` recomputation.
* `keyChecksOneShardImported_of_pinnedVk`: combines `outerTiling2KeyCheckPinnedVk` with fixed
  traces `T` passing `KeyChecks.fixedTraceOk` and the static offline-certified root equality
  `k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]` to discharge CertiFRI's bundled
  `Profile.keyChecksOneShardImported`.
* `OuterSoundImportedInt` & `outerSoundImportedInt_of_check`: tight compact single-proof soundness
  with integer lookup balance (`balance := true` / `Model.balanceKeyOk`, concluding
  `OneShardStatementHoldsPlainBase`) at all three outer presets (`balanced`, `compact`, `fast`),
  from CertiFRI's `verifyCompactSingleBytes_soundness_ep1*_imported_plain_base_tight`.
* `oneShardStatementHoldsFieldPlainBase_of_plainBase`: shows integer-balance
  `OneShardStatementHoldsPlainBase` implies field-balance `OneShardStatementHoldsFieldPlainBase`,
  so both `balance := false` (`OuterCompact.outerVerify_sound`) and `balance := true`
  (`OuterSoundImportedInt`) feed directly into the `LeanTiling2V1` Option B and Option C
  `ProgramBridge` consumers.
* `outerTiling2ShrinkerVkPreimage` / `outerTiling2ShrinkerVkDigest` (transparent `--stark`) and
  `outerZkTiling2ShrinkerVkPreimage` / `outerZkTiling2ShrinkerVkDigest` (hiding `--stark-zk`):
  byte-exact Lean mirrors of `compute_aiur_shrinker_vk_digest_with_hops` for `lowering = 3`
  (`lean-tiling2-v1`) and `hops ∈ 1..=8` with ordered `HopPin` bindings. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact

/-! ## `StarkShrinkNarrow` entry names -/

/-- The narrow-tiling multi-arity recursive verifier entry point (`StarkVerifierOuterHop`). -/
def narrowRecursionEntry : String := MultiStark.StarkShrinkNarrow.recursionEntry

/-- The narrow-tiling multi-arity compression wrapper entry point. -/
def narrowCompressWrapEntry : String := MultiStark.StarkShrinkNarrow.compressWrapEntry

/-- The fixed-hop wrapper root entry point (predecessor key pinned in fixed tables). -/
def narrowFixedHopRootEntry : String := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry

/-- The fixed-hop wrapper direct pinned entry point. -/
def narrowFixedHopPinnedEntry : String := MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry

/-! ## `LeanTiling2V1` outer profile and pinned-VK structural key check -/

/-- **Outer compact profile for `LeanTiling2V1`**, parameterized by:
* `balance`: whether `statementChecks` is enabled (required for CertiFRI's integer-balance
  `Model.balanceKeyOk` theorems `balance := true`; `false` for field-balance `OuterCompact`).
* `rejectInactive`: whether the verifier rejects proofs leaving any preprocessed circuit inactive
  (`Admissible.fixedActiveOk`), used by multi-circuit Option B (`MixedCompact`).

At `balance = false, rejectInactive = false`, this is definitionally `OuterCompact.outerProfile false`. -/
def outerTiling2Profile (balance rejectInactive : Bool) (profile : String) : Option Profile :=
  (outerProfile false profile).map fun P =>
    { P with
      statementChecks := balance
      rejectInactivePreprocessed := rejectInactive }

theorem outerTiling2Profile_false_false (profile : String) :
    outerTiling2Profile false false profile = outerProfile false profile := by
  unfold outerTiling2Profile outerProfile
  split <;> rfl

theorem outerProfileStrict_eq_outerTiling2Profile (profile : String) :
    outerProfileStrict false profile = outerTiling2Profile false true profile := by
  unfold outerProfileStrict outerTiling2Profile outerProfile
  split <;> rfl

theorem outerTiling2Profile_multiArity {balance rejectInactive : Bool} {profile : String}
    {P : Profile} (hP : outerTiling2Profile balance rejectInactive profile = some P) :
    P.multiArity = true := by
  unfold outerTiling2Profile outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

theorem outerTiling2Profile_statementChecks {rejectInactive : Bool} {profile : String}
    {P : Profile} (hP : outerTiling2Profile true rejectInactive profile = some P) :
    P.statementChecks = true := by
  unfold outerTiling2Profile at hP
  cases hp : outerProfile false profile with
  | none => simp [hp] at hP
  | some P0 => simp [hp] at hP; subst hP; rfl

theorem outerTiling2Profile_rejectInactive {balance : Bool} {profile : String}
    {P : Profile} (hP : outerTiling2Profile balance true profile = some P) :
    P.rejectInactivePreprocessed = true := by
  unfold outerTiling2Profile at hP
  cases hp : outerProfile false profile with
  | none => simp [hp] at hP
  | some P0 => simp [hp] at hP; subst hP; rfl

/-- **Pinned-VK structural key check for `LeanTiling2V1`**: runs `decodeKey`, `toSystem`,
`k.wireOk`, `k.check`, `pinnedFixedMetaOk`, `KeyChecks.oneShardSysOk P pre sys balance true`
(including `Model.balanceKeyOk` and `P.statementChecks` when `balance = true`), and
`KeyChecks.oneShardGateOk P sys`, WITHOUT live pure-Lean `FixedKeygen.fixedRoot` recomputation. -/
def outerTiling2KeyCheckPinnedVk (balance rejectInactive : Bool) (profile : String)
    (key : ByteArray) : Bool :=
  match outerTiling2Profile balance rejectInactive profile, outerPreset profile, decodeKey key with
  | some P, some pre, some k =>
    match k.toSystem with
    | none => false
    | some sys =>
      k.wireOk && k.check && pinnedFixedMetaOk sys k.preprocessedCommit
        && KeyChecks.oneShardSysOk P pre sys balance true
        && KeyChecks.oneShardGateOk P sys
  | _, _, _ => false

theorem outerTiling2KeyCheckPinnedVk_false_false (profile : String) (key : ByteArray) :
    outerTiling2KeyCheckPinnedVk false false profile key = outerKeyCheckPinnedVk profile key := by
  unfold outerTiling2KeyCheckPinnedVk outerKeyCheckPinnedVk
  rw [outerTiling2Profile_false_false]
  rfl

/-- Specification of `outerTiling2KeyCheckPinnedVk`. -/
theorem outerTiling2KeyCheckPinnedVk_spec {balance rejectInactive : Bool} {profile : String}
    {key : ByteArray} (hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile key = true) :
    ∃ P pre k sys, outerTiling2Profile balance rejectInactive profile = some P ∧
      outerPreset profile = some pre ∧
      decodeKey key = some k ∧ k.toSystem = some sys ∧
      k.wireOk = true ∧ k.check = true ∧ pinnedFixedMetaOk sys k.preprocessedCommit = true ∧
      KeyChecks.oneShardSysOk P pre sys balance true = true ∧
      KeyChecks.oneShardGateOk P sys = true := by
  unfold outerTiling2KeyCheckPinnedVk at hk
  cases hP : outerTiling2Profile balance rejectInactive profile with
  | none => simp [hP] at hk
  | some P =>
    cases hpre : outerPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hd : decodeKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        cases hs : k.toSystem with
        | none => simp [hs] at hk
        | some sys =>
          simp only [hs, Bool.and_eq_true] at hk
          obtain ⟨⟨⟨⟨hw, hck⟩, hmeta⟩, hsys⟩, hgate⟩ := hk
          exact ⟨P, pre, k, sys, rfl, rfl, rfl, hs, hw, hck, hmeta, hsys, hgate⟩

/-! ## Bridging Decision #7 pinned-VK checks + static `hRoot` to CertiFRI's `keyChecksOneShardImported` -/

/-- **Pinned-VK check + offline-certified fixed-trace root discharges CertiFRI's
`Profile.keyChecksOneShardImported`.** Given that the compact key bytes pass the fast structural
pinned-VK check `outerTiling2KeyCheckPinnedVk`, and given fixed traces `T` of the right shape whose
commitment root matches `k.preprocessedCommit` (`hRoot`, certified offline for the pinned VK),
CertiFRI's full `keyChecksOneShardImported` returns `true` — for both `balance = false` (field
balance) and `balance = true` (integer balance / `Model.balanceKeyOk`). -/
theorem keyChecksOneShardImported_of_pinnedVk {balance rejectInactive : Bool}
    {profile : String} {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true)
    (hP : outerTiling2Profile balance rejectInactive profile = some P)
    (hpre : outerPreset profile = some pre)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    P.keyChecksOneShardImported pre vkBytes T balance true = true := by
  obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, hsysOk, hgate⟩ :=
    outerTiling2KeyCheckPinnedVk_spec hk
  rw [hP] at hP'; cases hP'
  rw [hpre] at hpre'; cases hpre'
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  unfold Profile.keyChecksOneShardImported
  simp only [hdec, hsys, hw, hck, hT, hRoot, decide_true, hsysOk, hgate, Bool.and_true]

/-- Direct corollary for `OuterCompact.outerKeyCheckPinnedVk` (`balance = false`,
`rejectInactive = false`). -/
theorem keyChecksOneShardImported_of_outerKeyCheckPinnedVk
    {profile : String} {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : outerKeyCheckPinnedVk profile vkBytes = true)
    (hP : outerProfile false profile = some P)
    (hpre : outerPreset profile = some pre)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    P.keyChecksOneShardImported pre vkBytes T false true = true :=
  keyChecksOneShardImported_of_pinnedVk
    (balance := false) (rejectInactive := false)
    (by rwa [outerTiling2KeyCheckPinnedVk_false_false])
    (by rwa [outerTiling2Profile_false_false]) hpre hdec hsys hT hRoot

/-! ## Tight compact single-proof soundness with integer balance (`balance := true` / `Model.balanceKeyOk`) -/

/-- **The tight integer-balance statement of an outer key with fixed traces `T`**: identical to
`OuterCompact.OuterSoundImported` except concluding `OneShardStatementHoldsPlainBase` (integer
lookup balance via `Model.balanceKeyOk`) instead of `OneShardStatementHoldsFieldPlainBase`. -/
def OuterSoundImportedInt (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W

private theorem outerSoundImportedInt_lb5 (pr : Lb5OneShardPreset) {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    OuterSoundImportedInt P vkBytes k sys T := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hdecKW := decodeKey_keyWith (Key.wireOk_spec hw) hck'
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_lb5_keyed_field_base_tightWith
      (qlog := Stark.quotientLog) pr
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum default
  simp only [← fixedSingleCheckOf_eq_with] at hcomp
  simp only [← verifyCompactSingleBytesOf_eq_with] at hbound
  refine ⟨hkd, ?_, fun verifyM' adv attempt out l hout hG => ?_, fun G c p =>
    verifyCompactSingleBytesOf_congr_key (hdec.trans hdec'.symm) c p,
    verifyM, hcomp, fun A adv Q W hadv hload output => ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf hshards1
        (pr.multiArity hfri) hdecKW (keyWith_toSystem (hsys default)) hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)

/-- CertiFRI's checked integer-balance compact theorem for an imported key at every outer preset
(`balanced`, `compact` = `.ultraZk`, `fast`, and their `lb = 5` counterparts). -/
theorem outerSoundImportedInt_of_check {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast ∨
      pre = .balancedLb5 ∨ pre = .ultraZkLb5 ∨ pre = .fastLb5)
    (hchk : P.keyChecksOneShardImported pre vkBytes T true true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      OuterSoundImportedInt P vkBytes k sys T := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ :=
    KeyChecked.keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, hbal, hpl⟩ := KeyChecked.oneShardSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, sys, hdec, hks,
      verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base_tight
        hdec hw hck hks hT hroot hs1 (Preset.friOk_balanced hfri) hadm hnum hkey hstmt (hpl rfl)
        default⟩
  · exact ⟨k, sys, hdec, hks,
      verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base_tight
        hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZk hfri) hadm hnum hkey hstmt (hpl rfl)
        default⟩
  · exact ⟨k, sys, hdec, hks,
      verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base_tight
        hdec hw hck hks hT hroot hs1 (Preset.friOk_fast hfri) hadm hnum hkey hstmt (hpl rfl)
        default⟩
  · exact ⟨k, sys, hdec, hks,
      outerSoundImportedInt_lb5 .balancedLb5 hdec hw hck hks hT hroot hs1
        (Preset.friOk_balancedLb5 hfri) hadm hnum hkey hstmt (hpl rfl)⟩
  · exact ⟨k, sys, hdec, hks,
      outerSoundImportedInt_lb5 .ultraZkLb5 hdec hw hck hks hT hroot hs1
        (Preset.friOk_ultraZkLb5 hfri) hadm hnum hkey hstmt (hpl rfl)⟩
  · exact ⟨k, sys, hdec, hks,
      outerSoundImportedInt_lb5 .fastLb5 hdec hw hck hks hT hroot hs1
        (Preset.friOk_fastLb5 hfri) hadm hnum hkey hstmt (hpl rfl)⟩

/-- Field-balance compact soundness directly from the pinned-VK check and static `hRoot`. -/
theorem outerSoundImported_of_pinnedVk {rejectInactive : Bool}
    {profile : String} {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : outerTiling2KeyCheckPinnedVk false rejectInactive profile vkBytes = true)
    (hP : outerTiling2Profile false rejectInactive profile = some P)
    (hpre : outerPreset profile = some pre)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    OuterSoundImported P vkBytes k sys T := by
  have hkc := keyChecksOneShardImported_of_pinnedVk hk hP hpre hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hs⟩ := outerSoundImported_of_check (outerPreset_cases hpre) hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact hs

/-- Integer-balance (`balance := true` / `Model.balanceKeyOk`) compact soundness directly from the
pinned-VK check and static `hRoot`. -/
theorem outerSoundImportedInt_of_pinnedVk {rejectInactive : Bool}
    {profile : String} {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : outerTiling2KeyCheckPinnedVk true rejectInactive profile vkBytes = true)
    (hP : outerTiling2Profile true rejectInactive profile = some P)
    (hpre : outerPreset profile = some pre)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    OuterSoundImportedInt P vkBytes k sys T := by
  have hkc := keyChecksOneShardImported_of_pinnedVk hk hP hpre hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hs⟩ := outerSoundImportedInt_of_check (outerPreset_cases hpre) hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact hs

/-! ## Integer balance implies field balance (`OneShardStatementHoldsPlainBase → OneShardStatementHoldsFieldPlainBase`) -/

section PlainToField

private theorem filter_perm_partition {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter (fun x => !p x) ++ l.filter p)
  | [] => List.Perm.nil
  | x :: xs => by
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact (filter_perm_partition p xs).cons x
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ((filter_perm_partition p xs).cons x).trans List.perm_middle.symm

private theorem sum_filter_eq_sum_dedup {K : Type} [Field K] [DecidableEq K]
    (Q : List K → Bool) :
    ∀ (ms : List (List K)), ms.Nodup →
      ∀ (L : List (K × List K)), (∀ it ∈ L, it.2 ∈ ms) →
        ((L.filter fun it => Q it.2).map Prod.fst).sum =
          ((ms.filter Q).map fun m => ((L.filter fun it => decide (it.2 = m)).map Prod.fst).sum).sum
  | [], _, L, hL => by
    cases L with
    | nil => simp
    | cons x xs => exact absurd (hL x List.mem_cons_self) (by simp)
  | m :: ms, hnd, L, hL => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hm, hnd'⟩ := hnd
    have hsplit : L.Perm
        ((L.filter fun it => decide (it.2 = m)) ++ (L.filter fun it => !decide (it.2 = m))) := by
      have hp := filter_perm_partition (fun it : K × List K => decide (it.2 = m)) L
      exact hp.trans List.perm_append_comm
    have hsum1 : ((L.filter fun it => Q it.2).map Prod.fst).sum =
        (((L.filter fun it => decide (it.2 = m)).filter fun it => Q it.2).map Prod.fst).sum +
        (((L.filter fun it => !decide (it.2 = m)).filter fun it => Q it.2).map Prod.fst).sum := by
      have hp := (hsplit.filter (fun it : K × List K => Q it.2)).map Prod.fst
      rw [hp.sum_eq, List.filter_append, List.map_append, List.sum_append]
    have hLrest : ∀ it ∈ L.filter (fun it => !decide (it.2 = m)), it.2 ∈ ms := by
      intro it hit
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hit
      rcases List.mem_cons.mp (hL it hmem) with heq | hms
      · simp [heq] at hne
      · exact hms
    have hih := sum_filter_eq_sum_dedup Q ms hnd' (L.filter fun it => !decide (it.2 = m)) hLrest
    have hcongr : ∀ m' ∈ ms.filter Q,
        (((L.filter fun it => !decide (it.2 = m)).filter fun it => decide (it.2 = m')).map Prod.fst).sum =
          ((L.filter fun it => decide (it.2 = m')).map Prod.fst).sum := by
      intro m' hm'
      have hne : m' ≠ m := fun heq => hm (heq ▸ (List.mem_filter.mp hm').1)
      congr 2
      rw [List.filter_filter]
      apply List.filter_congr
      intro it _
      by_cases h1 : it.2 = m'
      · subst h1; simp [hne]
      · simp [h1]
    rw [List.map_congr_left hcongr] at hih
    have hhead : (((L.filter fun it => decide (it.2 = m)).filter fun it => Q it.2).map Prod.fst).sum =
        if Q m then ((L.filter fun it => decide (it.2 = m)).map Prod.fst).sum else 0 := by
      by_cases hQm : Q m = true
      · simp only [hQm, ↓reduceIte]
        congr 2
        rw [List.filter_filter]
        apply List.filter_congr
        intro it _
        by_cases h1 : it.2 = m
        · subst h1; simp [hQm]
        · simp [h1]
      · simp only [hQm, Bool.false_eq_true, ↓reduceIte]
        have hnil : (L.filter fun it => decide (it.2 = m)).filter (fun it => Q it.2) = [] := by
          rw [List.filter_eq_nil_iff]
          intro it hit
          have heq : it.2 = m := of_decide_eq_true (List.mem_filter.mp hit).2
          rw [heq]; exact hQm
        rw [hnil]; rfl
    rw [hsum1, hhead, hih, List.filter_cons]
    by_cases hQm : Q m = true
    · simp [hQm]
    · simp [hQm]

private theorem sum_cast_netBy {K : Type} [Field K] [DecidableEq K] (m : List K) :
    ∀ S : List (ℤ × List K),
      (((S.map fun it => ((it.1 : K), it.2)).filter fun it => decide (it.2 = m)).map Prod.fst).sum =
        ((netBy id S m : ℤ) : K)
  | [] => by simp [netBy]
  | (z, a) :: S => by
    rw [List.map_cons, List.filter_cons, netBy_cons]
    by_cases h : a = m
    · subst h
      simp [sum_cast_netBy a S]
    · simp [h, sum_cast_netBy m S]

/-- **Integer lookup balance (`PlainWitness`) implies field lookup balance (`Balanced`).** -/
theorem balanced_of_plainWitness {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {B : BatchBounds} {pre : BatchPreamble F D} {w : Selection (K := K) sys}
    (h : PlainWitness M sys T B pre w) :
    Cryptix.CertiFRI.Stark.Model.Balanced (batchItemsJ M sys pre w) := by
  obtain ⟨-, -, -, S, R, hS, -, -, hRnet, -, hIntBal, -⟩ := h
  set tl := batchItemsJT M sys (keyRecv sys) pre w with htl
  have hperm : (batchItemsJ M sys pre w).Perm (sendersOf tl ++ receiversOf tl) := by
    rw [← map_snd_batchItemsJT (M := M) (sys := sys) (keyRecv sys) pre w]
    have hp := (filter_perm_partition (fun it : Bool × K × List K => it.1) tl).map Prod.snd
    simpa only [List.map_append, sendersOf, receiversOf] using hp
  unfold Cryptix.CertiFRI.Stark.Model.Balanced
  intro p
  rw [((hperm.filter _).map Prod.fst).sum_eq]
  set L := sendersOf tl ++ receiversOf tl
  have hfc : ∀ (f g : K × List K → Bool), (∀ x ∈ L, f x = g x) →
      ((L.filter f).map Prod.fst).sum = ((L.filter g).map Prod.fst).sum := by
    intro f g hfg
    rw [List.filter_congr hfg]
  refine (hfc _ (fun it => decide (fpPoly it.2 = p))
    (fun _ _ => decide_eq_decide.mpr Iff.rfl)).trans ?_
  rw [sum_filter_eq_sum_dedup (fun m => decide (fpPoly m = p)) (L.map Prod.snd).dedup
    (List.nodup_dedup _) L (fun it hit => List.mem_dedup.mpr (List.mem_map.mpr ⟨it, hit, rfl⟩))]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  simp only [L, List.filter_append, List.map_append, List.sum_append]
  have hSsum : ((sendersOf tl |>.filter fun it => decide (it.2 = m)).map Prod.fst).sum =
      ((netBy id S m : ℤ) : K) := by
    rw [← hS]
    exact sum_cast_netBy m S
  have hRsum : ((receiversOf tl |>.filter fun it => decide (it.2 = m)).map Prod.fst).sum =
      ((netBy id R m : ℤ) : K) := by
    have hr := (hRnet m).symm
    convert hr using 3
  have h0 : netBy id (S ++ R) m = 0 := hIntBal m
  rw [hSsum, hRsum, ← Int.cast_add, ← netBy_append, h0, Int.cast_zero]

/-- **Integer-balance plain base statement implies field-balance plain base statement.** -/
theorem batchStatementHoldsFieldPlainBase_of_plainBase {F EF D K R : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [CommRing R]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {ι : F → R}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsPlainBase M sys T ι B pre) :
    BatchStatementHoldsFieldPlainBase M sys T ι B pre := by
  obtain ⟨w, t, hW, hT⟩ := h
  refine ⟨w, t, ?_, hT⟩
  have hbal := balanced_of_plainWitness hW
  obtain ⟨hdeg, hfix, hzeros, S, -, hS, hSw, -⟩ := hW
  exact ⟨hdeg, hfix, hzeros, fun _ => ⟨S, hS, hSw⟩, hbal⟩

/-- One-shard specialization: `OneShardStatementHoldsPlainBase` implies
`OneShardStatementHoldsFieldPlainBase`. -/
theorem oneShardStatementHoldsFieldPlainBase_of_plainBase {F EF D K R : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [CommRing R]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {ι : F → R}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsPlainBase M sys T ι B pre) :
    OneShardStatementHoldsFieldPlainBase M sys T ι B pre :=
  batchStatementHoldsFieldPlainBase_of_plainBase h

end PlainToField

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.keyChecksOneShardImported_of_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyChecksOneShardImported_of_pinnedVk

/-- info: 'Ix.Cert.ProgramBridge.outerSoundImportedInt_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSoundImportedInt_of_check

/-- info: 'Ix.Cert.ProgramBridge.outerSoundImportedInt_of_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSoundImportedInt_of_pinnedVk

/-- info: 'Ix.Cert.ProgramBridge.oneShardStatementHoldsFieldPlainBase_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oneShardStatementHoldsFieldPlainBase_of_plainBase

end Ix.Cert.ProgramBridge
