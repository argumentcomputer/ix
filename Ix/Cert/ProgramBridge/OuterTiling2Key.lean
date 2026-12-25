import Ix.Cert.ProgramBridge.OuterKey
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

/-! ## Multi-hop `LeanTiling2V1` shrinker VK digest (`hops ∈ 1..=8`, `lowering = 3`) -/

/-- A pinned predecessor hop inside a multi-hop (`hops ∈ 2..=8`) shrinker VK preimage,
mirroring `HopPin` in `crates/stark-shrinker/src/aiur_shrinker.rs`. When `tiling2Spec?` is `none`,
the hop is a wide 18-word `CompressWrap` / `FixedHop` hop; when `some spec`, it is an intermediate
`LeanTiling2V1` hop whose `Tiling2ClaimSpec` is bound into the domain-tagged suffix of
`outerTiling2ShrinkerVkPreimage`. -/
structure HopPin where
  vkDigest : Digest
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := none
  deriving DecidableEq, Repr

/-- Domain separation tag appended to `outerTiling2ShrinkerVkPreimage` whenever any predecessor hop
carries `tiling2Spec? = some _` (mirroring `crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def hopTiling2ShapesTag : List UInt8 :=
  "ix.shrinker.hop_tiling2_shapes.v1".toUTF8.toList

/-- Outermost `LeanTiling2V1` binding hashed into `outerTiling2ShrinkerVkPreimage` /
`outerZkTiling2ShrinkerVkPreimage` so `shrinker_vk_digest` commits to BOTH the outermost
entrypoint name (e.g. `"CompressWrap::verify_root"`, `"MultiStark::verify_multi_stark_proof"`,
`"FixedHop::verify_root"`, or `"FixedHop::verify_pinned"`) AND the full outermost
`Tiling2ClaimSpec` (`shardWidth`, `requestTemplate.size`, and every row's length and words). -/
structure OuterTiling2Binding where
  entrypoint : String
  claimSpec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec
  deriving BEq, DecidableEq, Repr

/-- Domain separation tag appended to `outerTiling2ShrinkerVkPreimage` /
`outerZkTiling2ShrinkerVkPreimage` to bind the outermost `LeanTiling2V1` entrypoint name and
full `Tiling2ClaimSpec` (`OUTER_TILING2_BINDING_TAG` in
`crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def outerTiling2BindingTag : List UInt8 :=
  "ix.shrinker.outer_tiling2_binding.v1".toUTF8.toList

/-- Canonical little-endian byte encoding of a `Tiling2ClaimSpec`
(`hash_tiling2_claim_shape` in `crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def encTiling2ClaimSpec (spec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec) : List UInt8 :=
  encU64 spec.shardWidth ++ encU64 spec.requestTemplate.size ++
    spec.requestTemplate.toList.flatMap (fun row =>
      encU64 row.size ++ row.toList.flatMap encU64)

/-- Canonical domain-tagged byte encoding of an outermost `LeanTiling2V1` binding:
`outerTiling2BindingTag ++ encU32 entrypoint.toUTF8.size ++ entrypoint.toUTF8 ++ encTiling2ClaimSpec claimSpec`. -/
def encOuterTiling2Binding (b : OuterTiling2Binding) : List UInt8 :=
  let epBytes := b.entrypoint.toUTF8.toList
  outerTiling2BindingTag ++ encU32 epBytes.length ++ epBytes ++ encTiling2ClaimSpec b.claimSpec

/-- **The preimage of the `shrinker_vk_digest` for a transparent `LeanTiling2V1` outer key**
(`compute_aiur_shrinker_vk_digest_with_hops` in `crates/stark-shrinker/src/aiur_shrinker.rs`):
envelope version `3`, mode `--stark-128` (tag `1`), protocol `6`, extension degree `3`, tensor
batching (`1`), `compact-v1` codec (`1`), `hops` (`1..=8`), `lean-tiling2-v1` lowering (tag `3`),
pinned key policy (tag `0`); commitment and FRI parameters plus `zk_randomizer_width = 0` and
`min_log_degree = 0`; the primary claim header words `(entryWord0, entryWord1)` matching Rust
`Tiling2ClaimShape::entry_header_words()` (`(bus_code_0, root_key)` chunked, or `(bus_code_0, 0)`
unchunked); ordered `hopPins` (length `hops - 1`); the final outer key's digest and fixed-trace
roots; when at least one predecessor hop has `tiling2Spec? = some _`, the domain-tagged per-hop
`Tiling2ClaimSpec` suffix; and when `outerBinding? = some b` (always supplied for `LeanTiling2V1`
in Rust), the domain-tagged outermost entrypoint name and full outermost `Tiling2ClaimSpec`
(`encOuterTiling2Binding b`). -/
def outerTiling2ShrinkerVkPreimage (k : Key) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : List UInt8 :=
  let base :=
    encU16 3 ++ encU8 1 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 hops ++ encU8 3 ++
      encU8 0 ++
      ([k.params.logBlowup, k.params.capHeight, k.params.logFinalPolyLen, k.params.maxLogArity,
        k.params.numQueries, k.params.commitPowBits, k.params.queryPowBits, 0, 0].flatMap encU16) ++
      encU64 entryWord0 ++ encU64 entryWord1 ++ encU8 hopPins.length ++
      hopPins.flatMap (fun p => encDigest p.vkDigest ++ encU64 p.entryCallChannel ++ encU64 p.entryFnIndex) ++
      encDigest k.vkDigest ++
      (match k.preprocessedCommit with
        | none => encU8 0
        | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)
  let withHops :=
    if hopPins.any (fun p => p.tiling2Spec?.isSome) then
      base ++ hopTiling2ShapesTag ++
        hopPins.flatMap (fun p =>
          match p.tiling2Spec? with
          | none => encU8 0
          | some spec => encU8 1 ++ encTiling2ClaimSpec spec)
    else
      base
  match outerBinding? with
  | none => withHops
  | some b => withHops ++ encOuterTiling2Binding b

/-- **The `shrinker_vk_digest` of a transparent `LeanTiling2V1` outer key.** -/
def outerTiling2ShrinkerVkDigest (k : Key) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : Digest :=
  Blake3.deriveKey shrinkerVkContext
    ⟨(outerTiling2ShrinkerVkPreimage k entryWord0 entryWord1 hops hopPins outerBinding?).toArray⟩

/-- **The preimage of the `shrinker_vk_digest` for a hiding (`--stark-zk`) `LeanTiling2V1` outer key**
(`compute_aiur_shrinker_vk_digest_with_hops` in `crates/stark-shrinker/src/aiur_shrinker.rs`,
mode `ShrinkMode::Stark128Zk = 2`): identical byte-for-byte to `outerTiling2ShrinkerVkPreimage`
except with mode byte `encU8 2`, hiding parameters `k.randomizerWidth` and `k.minLogDegree` as
the final two `u16` parameters in the 9-element FRI/ZK parameter tuple, and `k.key.*` for the
underlying key parameters, digest, and salted preprocessed commitment roots (`hops ∈ 1..=8`). -/
def outerZkTiling2ShrinkerVkPreimage (k : ZkKey) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : List UInt8 :=
  let base :=
    encU16 3 ++ encU8 2 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 hops ++ encU8 3 ++
      encU8 0 ++
      ([k.key.params.logBlowup, k.key.params.capHeight, k.key.params.logFinalPolyLen,
        k.key.params.maxLogArity, k.key.params.numQueries, k.key.params.commitPowBits,
        k.key.params.queryPowBits, k.randomizerWidth, k.minLogDegree].flatMap encU16) ++
      encU64 entryWord0 ++ encU64 entryWord1 ++ encU8 hopPins.length ++
      hopPins.flatMap (fun p => encDigest p.vkDigest ++ encU64 p.entryCallChannel ++ encU64 p.entryFnIndex) ++
      encDigest k.key.vkDigest ++
      (match k.key.preprocessedCommit with
        | none => encU8 0
        | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)
  let withHops :=
    if hopPins.any (fun p => p.tiling2Spec?.isSome) then
      base ++ hopTiling2ShapesTag ++
        hopPins.flatMap (fun p =>
          match p.tiling2Spec? with
          | none => encU8 0
          | some spec => encU8 1 ++ encTiling2ClaimSpec spec)
    else
      base
  match outerBinding? with
  | none => withHops
  | some b => withHops ++ encOuterTiling2Binding b

/-- **The `shrinker_vk_digest` of a hiding (`--stark-zk`) `LeanTiling2V1` outer key.** -/
def outerZkTiling2ShrinkerVkDigest (k : ZkKey) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : Digest :=
  Blake3.deriveKey shrinkerVkContext
    ⟨(outerZkTiling2ShrinkerVkPreimage k entryWord0 entryWord1 hops hopPins outerBinding?).toArray⟩

/-- **Mode separation between transparent (`--stark-128`, tag `1`) and hiding (`--stark-zk`,
tag `2`) `LeanTiling2V1` shrinker VK preimages** for arbitrary outermost bindings: the preimages
always differ at byte index `2`. -/
theorem outerTiling2ShrinkerVkPreimage_ne_zk_bound (k : Key) (zk : ZkKey)
    (e0 e1 h0 e0' e1' h1 : Nat) (pins pins' : List HopPin)
    (ob ob' : Option OuterTiling2Binding) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h0 pins ob ≠
      outerZkTiling2ShrinkerVkPreimage zk e0' e1' h1 pins' ob' := by
  intro heq
  have h1 : encU16 3 ++ encU8 1 = [(3 : UInt8), 0, 1] := rfl
  have h2 : encU16 3 ++ encU8 2 = [(3 : UInt8), 0, 2] := rfl
  have hget := congrArg (fun l => l[2]?) heq
  unfold outerTiling2ShrinkerVkPreimage outerZkTiling2ShrinkerVkPreimage at hget
  dsimp only at hget
  cases ob <;> cases ob' <;>
    cases ha : (pins.any fun p => p.tiling2Spec?.isSome) <;>
    cases hb : (pins'.any fun p => p.tiling2Spec?.isSome) <;>
    simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hget <;>
    simp only [List.append_assoc, h1, h2] at hget <;>
    simp at hget

/-- **Mode separation between transparent (`--stark-128`, tag `1`) and hiding (`--stark-zk`,
tag `2`) `LeanTiling2V1` shrinker VK preimages**: the preimages always differ at byte index `2`,
regardless of keys, entry header words, hop counts, or predecessor hop pins. -/
theorem outerTiling2ShrinkerVkPreimage_ne_zk (k : Key) (zk : ZkKey)
    (e0 e1 h0 e0' e1' h1 : Nat) (pins pins' : List HopPin) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h0 pins ≠
      outerZkTiling2ShrinkerVkPreimage zk e0' e1' h1 pins' :=
  outerTiling2ShrinkerVkPreimage_ne_zk_bound k zk e0 e1 h0 e0' e1' h1 pins pins' none none

/-- Outermost binding separation: any bound `LeanTiling2V1` shrinker VK preimage is strictly
longer than (and hence never collides with) an unbound preimage for the same key and hops. -/
theorem outerTiling2ShrinkerVkPreimage_bound_ne_unbound (k : Key)
    (e0 e1 h : Nat) (pins : List HopPin) (b : OuterTiling2Binding) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b) ≠
      outerTiling2ShrinkerVkPreimage k e0 e1 h pins none := by
  intro heq
  have hlen := congrArg List.length heq
  unfold outerTiling2ShrinkerVkPreimage at hlen
  dsimp only at hlen
  have hpos : 0 < (encOuterTiling2Binding b).length := by
    unfold encOuterTiling2Binding
    simp only [List.length_append]
    have h4 : (encU32 b.entrypoint.toUTF8.toList.length).length = 4 := rfl
    omega
  rw [List.length_append] at hlen
  omega

/-- Outermost binding sensitivity (transparent): distinct `encOuterTiling2Binding` encodings
always produce distinct `outerTiling2ShrinkerVkPreimage` byte lists. -/
theorem outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne (k : Key)
    (e0 e1 h : Nat) (pins : List HopPin) {b1 b2 : OuterTiling2Binding}
    (hne : encOuterTiling2Binding b1 ≠ encOuterTiling2Binding b2) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b1) ≠
      outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b2) := by
  intro heq
  unfold outerTiling2ShrinkerVkPreimage at heq
  dsimp only at heq
  exact hne (List.append_cancel_left heq)

/-- Outermost binding sensitivity (hiding `--stark-zk`): distinct `encOuterTiling2Binding`
encodings always produce distinct `outerZkTiling2ShrinkerVkPreimage` byte lists. -/
theorem outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne (k : ZkKey)
    (e0 e1 h : Nat) (pins : List HopPin) {b1 b2 : OuterTiling2Binding}
    (hne : encOuterTiling2Binding b1 ≠ encOuterTiling2Binding b2) :
    outerZkTiling2ShrinkerVkPreimage k e0 e1 h pins (some b1) ≠
      outerZkTiling2ShrinkerVkPreimage k e0 e1 h pins (some b2) := by
  intro heq
  unfold outerZkTiling2ShrinkerVkPreimage at heq
  dsimp only at heq
  exact hne (List.append_cancel_left heq)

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

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_zk

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_zk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_zk_bound

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_bound_ne_unbound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_bound_ne_unbound

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne

/-- info: 'Ix.Cert.ProgramBridge.outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne

end Ix.Cert.ProgramBridge
