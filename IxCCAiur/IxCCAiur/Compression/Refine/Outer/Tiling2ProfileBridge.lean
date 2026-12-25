import Ix.Cert.ProgramBridge.Tiling2Check.Compose
import Ix.Cert.ProgramBridge.SegOuterProfile
import Ix.Cert.MultiStark.OuterCompact
import IxCCAiur.Compression.WireBridge.OuterHopBudget
import IxCCAiur.Compression.WireBridge.FixedActive
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
import Cryptix.CertiFRI.P3.Compact

/-! # Profile bridge between `Ix.Cert.ProgramBridge.tiling2HopProfile` and `WireBridge.outerTiling2Profile`

Relates all seven `Cryptix.CertiFRI.Stark.Profile` fields (`fri`, `bounds`, `listSize`, `zk`,
`rejectInactivePreprocessed`, `stage1Pinning`, `statementChecks`) across:

* `Ix.Cert.ProgramBridge.tiling2HopProfile` (`Ix/Cert/ProgramBridge/Tiling2Check/Compose.lean`)
* `WireBridge.outerTiling2Profile` (`IxCCAiur/Compression/WireBridge/OuterHopBudget.lean`)
* `Ix.Cert.ProgramBridge.segHopProfile` (`Ix/Cert/ProgramBridge/SegOuterProfile.lean`)
* `Ix.Cert.MultiStark.OuterCompact.outerProfile` and `outerProfileStrict`
  (`Ix/Cert/MultiStark/OuterCompact.lean`)

and resolves the `rejectInactivePreprocessed` mismatch (`SegOuterProfile.lean:54` `false` vs
`OuterCompact.lean:91` `true` / `tiling2HopProfile` `true`) via `Admissible.fixedActiveOk` and
`WireBridge.fixedActiveOk_of_verifyShards`.
-/

set_option autoImplicit false

namespace Refine.Outer.Tiling2ProfileBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.ProgramBridge
open StarkWire CompressWrapPure
open WireBridge (SysKeyRel LRel HeaderRel shardHeaderListToList)

/-! ## 1. Definitional profile and bounds equalities (all 7 `Profile` fields) -/

theorem segRowsBudget_eq_outerRowsBudget (L : Nat) :
    segRowsBudget L = WireBridge.outerRowsBudget L := rfl

theorem segHopBounds_eq_outerSegBounds (key : Key) (sys : System Goldilocks Digest) (L : Nat) :
    segHopBounds key sys L = WireBridge.outerSegBounds key sys L := rfl

theorem segHopProfile_eq_outerSegProfile (key : Key) (sys : System Goldilocks Digest) :
    segHopProfile key sys = WireBridge.outerSegProfile key sys := rfl

theorem tiling2HopSizeBounds_eq_outerTiling2SizeBounds (key : Key) :
    tiling2HopSizeBounds key = WireBridge.outerTiling2SizeBounds key := rfl

theorem tiling2HopBounds_eq_outerTiling2Bounds (key : Key) (sys : System Goldilocks Digest) :
    tiling2HopBounds key sys = WireBridge.outerTiling2Bounds key sys := rfl

/-- Explicit field-by-field equality of all seven `Profile` fields between
`Ix.Cert.ProgramBridge.tiling2HopProfile` and `WireBridge.outerTiling2Profile`. -/
theorem tiling2HopProfile_fields_eq_outerTiling2Profile
    (key : Key) (sys : System Goldilocks Digest) :
    (tiling2HopProfile key sys).fri = (WireBridge.outerTiling2Profile key sys).fri ∧
    (tiling2HopProfile key sys).bounds = (WireBridge.outerTiling2Profile key sys).bounds ∧
    (tiling2HopProfile key sys).listSize = (WireBridge.outerTiling2Profile key sys).listSize ∧
    (tiling2HopProfile key sys).zk = (WireBridge.outerTiling2Profile key sys).zk ∧
    (tiling2HopProfile key sys).rejectInactivePreprocessed =
      (WireBridge.outerTiling2Profile key sys).rejectInactivePreprocessed ∧
    (tiling2HopProfile key sys).stage1Pinning =
      (WireBridge.outerTiling2Profile key sys).stage1Pinning ∧
    (tiling2HopProfile key sys).statementChecks =
      (WireBridge.outerTiling2Profile key sys).statementChecks :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`Ix.Cert.ProgramBridge.tiling2HopProfile = WireBridge.outerTiling2Profile`**
(proved via explicit equality of all seven `Profile` fields). -/
theorem tiling2HopProfile_eq_outerHopProfile
    (key : Key) (sys : System Goldilocks Digest) :
    tiling2HopProfile key sys = WireBridge.outerTiling2Profile key sys := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tiling2HopProfile_fields_eq_outerTiling2Profile key sys
  cases hp : tiling2HopProfile key sys
  cases ho : WireBridge.outerTiling2Profile key sys
  simp only [hp, ho] at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

/-- Exact relation between `tiling2HopProfile` and `segHopProfile`: identical except for
`bounds` (recomputed at `shards = 1, messages = 0`) and `rejectInactivePreprocessed := true`. -/
theorem tiling2HopProfile_eq_segHopProfile_strict
    (key : Key) (sys : System Goldilocks Digest) :
    tiling2HopProfile key sys =
      { segHopProfile key sys with
        bounds := tiling2HopBounds key sys
        rejectInactivePreprocessed := true } := rfl

theorem tiling2HopProfile_multiArity (key : Key) (sys : System Goldilocks Digest) :
    (tiling2HopProfile key sys).multiArity = true := rfl

theorem tiling2HopProfile_friOk (key : Key) (sys : System Goldilocks Digest) :
    Preset.ultraZk.friOk (tiling2HopProfile key sys) = true :=
  tiling2HopProfile_eq_outerHopProfile key sys ▸ WireBridge.outerTiling2Profile_friOk key sys

/-! ## 2. Exact relation to `OuterCompact.outerProfile` and `OuterCompact.outerProfileStrict` -/

theorem outerProfile_compact_eq (zk : Bool) :
    outerProfile zk "compact" = some
      { fri := FriParams.ultraCompact400KBZk
        bounds := outerBounds
        listSize := Preset.ultraZk.listBound
        zk := zk } := rfl

theorem outerProfileStrict_compact_eq (zk : Bool) :
    outerProfileStrict zk "compact" = some
      { fri := FriParams.ultraCompact400KBZk
        bounds := outerBounds
        listSize := Preset.ultraZk.listBound
        zk := zk
        rejectInactivePreprocessed := true } := rfl

theorem outerProfileStrict_balanced_eq (zk : Bool) :
    outerProfileStrict zk "balanced" = some
      { fri := FriParams.compact400KBBalanced
        bounds := outerBounds
        listSize := Preset.balanced.listBound
        zk := zk
        rejectInactivePreprocessed := true } := rfl

/-- Exact comparison across all seven `Profile` fields between `tiling2HopProfile` (pinned
intermediate hops 2–3), `segHopProfile` (pinned segmented hop 1), `outerProfile false "compact"`,
and `outerProfileStrict false "compact"` (unpinned terminal outer proof). -/
theorem tiling2HopProfile_rel_outerCompact_compact
    (key : Key) (sys : System Goldilocks Digest) :
    ∃ P0 PS : Profile,
      outerProfile false "compact" = some P0 ∧
      outerProfileStrict false "compact" = some PS ∧
      PS = { P0 with rejectInactivePreprocessed := true } ∧
      (tiling2HopProfile key sys).fri = PS.fri ∧
      (tiling2HopProfile key sys).fri = (segHopProfile key sys).fri ∧
      (tiling2HopProfile key sys).listSize = PS.listSize ∧
      (tiling2HopProfile key sys).listSize = (segHopProfile key sys).listSize ∧
      (tiling2HopProfile key sys).zk = PS.zk ∧
      (tiling2HopProfile key sys).zk = (segHopProfile key sys).zk ∧
      (tiling2HopProfile key sys).rejectInactivePreprocessed = true ∧
      PS.rejectInactivePreprocessed = true ∧
      (segHopProfile key sys).rejectInactivePreprocessed = false ∧
      P0.rejectInactivePreprocessed = false ∧
      (tiling2HopProfile key sys).statementChecks = PS.statementChecks ∧
      (tiling2HopProfile key sys).statementChecks = (segHopProfile key sys).statementChecks ∧
      (tiling2HopProfile key sys).stage1Pinning = true ∧
      (segHopProfile key sys).stage1Pinning = true ∧
      PS.stage1Pinning = false ∧
      (tiling2HopProfile key sys).bounds.shards = PS.bounds.shards ∧
      (tiling2HopProfile key sys).bounds.messages = PS.bounds.messages := by
  refine ⟨_, _, outerProfile_compact_eq false, outerProfileStrict_compact_eq false,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact relation between `WireBridge.outerTiling2ProfileBalanced` and
`OuterCompact.outerProfileStrict false "balanced"` / `WireBridge.outerSegProfileBalanced`. -/
theorem outerTiling2ProfileBalanced_rel_outerCompact_balanced
    (key : Key) (sys : System Goldilocks Digest) :
    ∃ PS : Profile,
      outerProfileStrict false "balanced" = some PS ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).fri = PS.fri ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).fri =
        (WireBridge.outerSegProfileBalanced key sys).fri ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).listSize = PS.listSize ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).zk = PS.zk ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).rejectInactivePreprocessed = true ∧
      PS.rejectInactivePreprocessed = true ∧
      (WireBridge.outerSegProfileBalanced key sys).rejectInactivePreprocessed = false ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).statementChecks = PS.statementChecks ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).stage1Pinning = true ∧
      PS.stage1Pinning = false ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).bounds.shards = PS.bounds.shards ∧
      (WireBridge.outerTiling2ProfileBalanced key sys).bounds.messages = PS.bounds.messages := by
  refine ⟨_, outerProfileStrict_balanced_eq false,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Resolving `rejectInactivePreprocessed` via `Admissible.fixedActiveOk` -/

/-- `KeyChecks.pinnedSysOk` is invariant under toggling `rejectInactivePreprocessed`. -/
theorem pinnedSysOk_rejectInactive_eq (P : Profile) (pre : Preset)
    (sys : System Goldilocks Digest) (balance plain : Bool) (b : Bool) :
    KeyChecks.pinnedSysOk { P with rejectInactivePreprocessed := b } pre sys balance plain =
      KeyChecks.pinnedSysOk P pre sys balance plain := by
  cases pre <;> simp [KeyChecks.pinnedSysOk, Preset.friOk, Profile.multiArity]

/-- `KeyChecks.pinnedGateOk` is invariant under toggling `rejectInactivePreprocessed`. -/
theorem pinnedGateOk_rejectInactive_eq (P : Profile) (sys : System Goldilocks Digest) (b : Bool) :
    KeyChecks.pinnedGateOk { P with rejectInactivePreprocessed := b } sys =
      KeyChecks.pinnedGateOk P sys := rfl

/-- `Profile.keyChecksPinnedImported` is invariant under toggling `rejectInactivePreprocessed`. -/
theorem keyChecksPinnedImported_rejectInactive_eq (P : Profile) (pre : Preset)
    (vkBytes : ByteArray) (T : FixedTrace Goldilocks) (balance plain : Bool) (b : Bool) :
    ({ P with rejectInactivePreprocessed := b }).keyChecksPinnedImported
        pre vkBytes T balance plain =
      P.keyChecksPinnedImported pre vkBytes T balance plain := by
  unfold Profile.keyChecksPinnedImported
  split
  · rfl
  · split
    · rfl
    · simp only [pinnedSysOk_rejectInactive_eq, pinnedGateOk_rejectInactive_eq]

/-- `Profile.preambleChecks` with `rejectInactivePreprocessed := true` always implies
`Profile.preambleChecks` for any setting of `rejectInactivePreprocessed`. -/
theorem preambleChecks_of_strict {P : Profile} {sys : System Goldilocks Digest} {b : Batch}
    (h : ({ P with rejectInactivePreprocessed := true }).preambleChecks sys b = true) :
    P.preambleChecks sys b = true := by
  simp only [Profile.preambleChecks, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_true, Bool.false_or] at h ⊢
  exact ⟨h.1, Or.inr h.2.1, h.2.2⟩

/-- Upgrading `Profile.preambleChecks` to `rejectInactivePreprocessed := true` given
`Admissible.fixedActiveOk sys b.preamble = true`. -/
theorem preambleChecks_strict_of_fixedActive {P : Profile} {sys : System Goldilocks Digest}
    {b : Batch} (hpre : P.preambleChecks sys b = true)
    (hfix : Admissible.fixedActiveOk sys b.preamble = true) :
    ({ P with rejectInactivePreprocessed := true }).preambleChecks sys b = true := by
  simp only [Profile.preambleChecks, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_true, Bool.false_or] at hpre ⊢
  exact ⟨hpre.1, hfix, hpre.2.2⟩

/-- Under `Admissible.fixedActiveOk`, `Profile.preambleChecks` is equivalent with
`rejectInactivePreprocessed := true` vs arbitrary `P`. -/
theorem preambleChecks_strict_iff_of_fixedActive {P : Profile} {sys : System Goldilocks Digest}
    {b : Batch} (hfix : Admissible.fixedActiveOk sys b.preamble = true) :
    ({ P with rejectInactivePreprocessed := true }).preambleChecks sys b = true ↔
      P.preambleChecks sys b = true :=
  ⟨preambleChecks_of_strict, fun h => preambleChecks_strict_of_fixedActive h hfix⟩

/-- Under `Admissible.fixedActiveOk`, `Profile.pinnedPreambleChecks` is equivalent with
`rejectInactivePreprocessed := true` vs arbitrary `P`. -/
theorem pinnedPreambleChecks_strict_iff_of_fixedActive {P : Profile}
    {sys : System Goldilocks Digest} {b : Batch}
    (hfix : Admissible.fixedActiveOk sys b.preamble = true) :
    ({ P with rejectInactivePreprocessed := true }).pinnedPreambleChecks sys b = true ↔
      P.pinnedPreambleChecks sys b = true := by
  simp only [Profile.pinnedPreambleChecks, Bool.and_eq_true,
    preambleChecks_strict_iff_of_fixedActive hfix]

/-- Weakening `Profile.verifyBytesPinnedWith`: strict acceptance implies acceptance at `P`. -/
theorem verifyBytesPinnedWith_of_strict {qlog : Circuit Goldilocks → Nat} {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : ({ P with rejectInactivePreprocessed := true }).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold Profile.verifyBytesPinnedWith at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hflag
    rw [ite_eq_right hflag]
    cases hdec : decodeKey vkBytes with
    | none => simp [hdec] at h
    | some k =>
      cases hsys : k.toPinnedSystem with
      | none => simp [hdec, hsys] at h
      | some sys =>
        simp only [hdec, hsys] at h ⊢
        split at h
        · cases h
        · rename_i hfri
          rw [ite_eq_right hfri]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => simp [hcl] at h
          | some exp =>
            cases hm : decodeMessages messagesBytes with
            | none => simp [hcl, hm] at h
            | some msgs =>
              cases hpb : decodeBatchPinned proofBytes with
              | none => simp [hcl, hm, hpb] at h
              | some pb =>
                simp only [hcl, hm, hpb, Bool.and_eq_true] at h ⊢
                have hpre : P.pinnedPreambleChecks sys pb.batch = true := by
                  simp only [Profile.pinnedPreambleChecks, Bool.and_eq_true] at h ⊢
                  exact ⟨preambleChecks_of_strict h.1.1.1.1, h.1.1.1.2⟩
                exact ⟨⟨⟨hpre, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- Upgrading `Profile.verifyBytesPinnedWith` to `rejectInactivePreprocessed := true` when the
decoded batch satisfies `Admissible.fixedActiveOk`. -/
theorem verifyBytesPinnedWith_strict_of_fixedActive {qlog : Circuit Goldilocks → Nat} {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes = true)
    (hfix : ∀ k sys pb,
      decodeKey vkBytes = some k → k.toPinnedSystem = some sys →
      decodeBatchPinned proofBytes = some pb →
      Admissible.fixedActiveOk sys pb.batch.preamble = true) :
    ({ P with rejectInactivePreprocessed := true }).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold Profile.verifyBytesPinnedWith at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hflag
    rw [ite_eq_right hflag]
    cases hdec : decodeKey vkBytes with
    | none => simp [hdec] at h
    | some k =>
      cases hsys : k.toPinnedSystem with
      | none => simp [hdec, hsys] at h
      | some sys =>
        simp only [hdec, hsys] at h ⊢
        split at h
        · cases h
        · rename_i hfri
          rw [ite_eq_right hfri]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => simp [hcl] at h
          | some exp =>
            cases hm : decodeMessages messagesBytes with
            | none => simp [hcl, hm] at h
            | some msgs =>
              cases hpb : decodeBatchPinned proofBytes with
              | none => simp [hcl, hm, hpb] at h
              | some pb =>
                simp only [hcl, hm, hpb, Bool.and_eq_true] at h ⊢
                have hfa := hfix k sys pb hdec hsys hpb
                have hpre : ({ P with rejectInactivePreprocessed := true }).pinnedPreambleChecks
                    sys pb.batch = true :=
                  (pinnedPreambleChecks_strict_iff_of_fixedActive hfa).mpr h.1.1.1
                exact ⟨⟨⟨hpre, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- Equivalence between `P` and `{ P with rejectInactivePreprocessed := true }` for
`Profile.verifyBytesPinnedWith` under `Admissible.fixedActiveOk`. -/
theorem verifyBytesPinnedWith_strict_iff_of_fixedActive {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (hfix : ∀ k sys pb,
      decodeKey vkBytes = some k → k.toPinnedSystem = some sys →
      decodeBatchPinned proofBytes = some pb →
      Admissible.fixedActiveOk sys pb.batch.preamble = true) :
    ({ P with rejectInactivePreprocessed := true }).verifyBytesPinnedWith
        qlog vkBytes claimsBytes messagesBytes proofBytes = true ↔
      P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes = true :=
  ⟨verifyBytesPinnedWith_of_strict, fun h => verifyBytesPinnedWith_strict_of_fixedActive h hfix⟩

/-- Direct upgrade of `segHopProfile` (`rejectInactivePreprocessed := false`) to
`{ segHopProfile key sys with rejectInactivePreprocessed := true }` via
`WireBridge.fixedActiveOk_of_verifyShards`. -/
theorem verifyBytesPinnedWith_seg_strict_of_verifyShards {qlog : Circuit Goldilocks → Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {m : SysKey} {e : Nat} {headers : ShardHeaderList} {proofs : ShardProofList}
    {pinned : StarkWire.OpenedRound} {shard : Nat} {input : ByteList} {lch fch z0 acc : ExtGl}
    (h : (segHopProfile key sys).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true)
    (hvm : ∀ k sys' pb,
      decodeKey vkBytes = some k → k.toPinnedSystem = some sys' →
      decodeBatchPinned proofBytes = some pb →
      SysKeyRel m k ∧
      LRel HeaderRel (shardHeaderListToList headers) pb.batch.preamble.headers.toList ∧
      (verifyShardsWithFloor e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    ({ segHopProfile key sys with rejectInactivePreprocessed := true }).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true :=
  verifyBytesPinnedWith_strict_of_fixedActive h fun k sys' pb hdec hsys hpb => by
    obtain ⟨hrel, hh, hok⟩ := hvm k sys' pb hdec hsys hpb
    exact WireBridge.fixedActiveOk_of_verifyShards hrel hsys hh hok

/-- Direct upgrade of the non-strict tiling2 hop profile
(`{ segHopProfile key sys with bounds := tiling2HopBounds key sys }`) to
`tiling2HopProfile key sys` (`= WireBridge.outerTiling2Profile key sys`) via
`WireBridge.fixedActiveOk_of_verifyShards`. -/
theorem verifyBytesPinnedWith_tiling2_of_nonstrict_verifyShards {qlog : Circuit Goldilocks → Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {m : SysKey} {e : Nat} {headers : ShardHeaderList} {proofs : ShardProofList}
    {pinned : StarkWire.OpenedRound} {shard : Nat} {input : ByteList} {lch fch z0 acc : ExtGl}
    (h : ({ segHopProfile key sys with bounds := tiling2HopBounds key sys }).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true)
    (hvm : ∀ k sys' pb,
      decodeKey vkBytes = some k → k.toPinnedSystem = some sys' →
      decodeBatchPinned proofBytes = some pb →
      SysKeyRel m k ∧
      LRel HeaderRel (shardHeaderListToList headers) pb.batch.preamble.headers.toList ∧
      (verifyShardsWithFloor e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    (tiling2HopProfile key sys).verifyBytesPinnedWith
      qlog vkBytes claimsBytes messagesBytes proofBytes = true := by
  have heq : tiling2HopProfile key sys =
      { { segHopProfile key sys with bounds := tiling2HopBounds key sys } with
        rejectInactivePreprocessed := true } := rfl
  rw [heq]
  exact verifyBytesPinnedWith_strict_of_fixedActive h fun k sys' pb hdec hsys hpb => by
    obtain ⟨hrel, hh, hok⟩ := hvm k sys' pb hdec hsys hpb
    exact WireBridge.fixedActiveOk_of_verifyShards hrel hsys hh hok

/-- Equivalence between `OuterCompact.outerAccepts false` (`rejectInactivePreprocessed := false`)
and `OuterCompact.outerAcceptsStrict false` (`rejectInactivePreprocessed := true`) whenever the
decoded compact single proof satisfies `Admissible.fixedActiveOk`. -/
theorem outerAccepts_strict_iff_of_fixedActive
    {profile : String} {keyBytes claimsBytes proofBytes : ByteArray}
    (hfix : ∀ k sys,
      decodeKey keyBytes = some k → k.toSystem = some sys →
      Admissible.fixedActiveOk sys
        (compactSingleOf k.compactShape claimsBytes proofBytes).preamble = true) :
    outerAcceptsStrict false profile keyBytes claimsBytes proofBytes = true ↔
      outerAccepts false profile keyBytes claimsBytes proofBytes = true := by
  unfold outerAcceptsStrict outerAccepts outerProfileStrict
  cases hP : outerProfile false profile with
  | none => simp
  | some P =>
    simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte,
      Profile.verifyCompactSingleBytes]
    split
    · rfl
    · split
      · rfl
      · rename_i k hdec
        split
        · rfl
        · rename_i sys hsys
          split
          · rfl
          · split
            · rename_i claims p hcl hp
              have hfa : Admissible.fixedActiveOk sys (oneShardBatch claims p).preamble = true := by
                have h := hfix k sys hdec hsys
                simp only [compactSingleOf, hcl, hp,
                  Cryptix.CertiFRI.Exec.Stark.SAttemptPruned.preamble, oneShardBatch] at h ⊢
                exact h
              have hpre :
                  ({ P with rejectInactivePreprocessed := true }).preambleChecks sys
                      (oneShardBatch claims p) = true ↔
                    P.preambleChecks sys (oneShardBatch claims p) = true :=
                preambleChecks_strict_iff_of_fixedActive hfa
              have hvs :
                  ({ P with rejectInactivePreprocessed := true }).verifySingle
                      (v6SingleInit k) sys claims p =
                    P.verifySingle (v6SingleInit k) sys claims p := rfl
              have hst :
                  ({ P with rejectInactivePreprocessed := true }).statementAdmitted sys claims #[] =
                    P.statementAdmitted sys claims #[] := rfl
              simp only [Profile.singleCheck, Bool.and_eq_true, hpre, hvs, hst]
            · rfl

/-- Direct upgrade of `OuterCompact.outerAccepts false` to `OuterCompact.outerAcceptsStrict false`
via `WireBridge.fixedActiveOk_of_verifyShards`. -/
theorem outerAcceptsStrict_of_verifyShards
    {profile : String} {keyBytes claimsBytes proofBytes : ByteArray}
    {m : SysKey} {e : Nat} {headers : ShardHeaderList} {proofs : ShardProofList}
    {pinned : StarkWire.OpenedRound} {shard : Nat} {input : ByteList} {lch fch z0 acc : ExtGl}
    (hacc : outerAccepts false profile keyBytes claimsBytes proofBytes = true)
    (hvm : ∀ k sys,
      decodeKey keyBytes = some k → k.toSystem = some sys →
      ∃ kp : Key, decodeKey keyBytes = some kp ∧ kp.toPinnedSystem = some sys ∧
      SysKeyRel m kp ∧
      LRel HeaderRel (shardHeaderListToList headers)
        (compactSingleOf k.compactShape claimsBytes proofBytes).preamble.headers.toList ∧
      (verifyShardsWithFloor e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    outerAcceptsStrict false profile keyBytes claimsBytes proofBytes = true :=
  (outerAccepts_strict_iff_of_fixedActive fun k sys hdec hsys => by
    obtain ⟨kp, _, hpsys, hrel, hh, hok⟩ := hvm k sys hdec hsys
    exact WireBridge.fixedActiveOk_of_verifyShards hrel hpsys hh hok).mpr hacc

/-! ## 4. Axiom fences -/

/-- info: 'Refine.Outer.Tiling2ProfileBridge.tiling2HopProfile_eq_outerHopProfile' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2HopProfile_eq_outerHopProfile

/-- info: 'Refine.Outer.Tiling2ProfileBridge.tiling2HopProfile_rel_outerCompact_compact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2HopProfile_rel_outerCompact_compact

/-- info: 'Refine.Outer.Tiling2ProfileBridge.keyChecksPinnedImported_rejectInactive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyChecksPinnedImported_rejectInactive_eq

/-- info: 'Refine.Outer.Tiling2ProfileBridge.verifyBytesPinnedWith_strict_iff_of_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWith_strict_iff_of_fixedActive

/-- info: 'Refine.Outer.Tiling2ProfileBridge.verifyBytesPinnedWith_seg_strict_of_verifyShards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWith_seg_strict_of_verifyShards

/-- info: 'Refine.Outer.Tiling2ProfileBridge.verifyBytesPinnedWith_tiling2_of_nonstrict_verifyShards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWith_tiling2_of_nonstrict_verifyShards

/-- info: 'Refine.Outer.Tiling2ProfileBridge.outerAccepts_strict_iff_of_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerAccepts_strict_iff_of_fixedActive

/-- info: 'Refine.Outer.Tiling2ProfileBridge.outerAcceptsStrict_of_verifyShards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerAcceptsStrict_of_verifyShards

end Refine.Outer.Tiling2ProfileBridge
