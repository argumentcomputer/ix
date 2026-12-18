import IxCCAiur.Compression.WireBridge.AdmissionBridge
import IxCCAiur.Compression.WireBridge.StrictEntry
import IxCCAiur.Compression.WireBridge.Accept
import IxCCAiur.Compression.WireBridge.UnsegRomMirror
import CertiFriP3.KeyChecks

/-! # Outer-hop row budgets, profiles, and preamble policy (`WireBridge.OuterHopBudget`)

Generalizes `WireBridge.RowBudget`, `WireBridge.ClaimsBound`, and `WireBridge.MessagePolicy` from
the inner binary profile (`L = 5`, `logBlowup = 2`, `logFinalPolyLen = 0`, `maxLogArity = 1`) to
the outer pinned multi-arity profiles (`L ∈ {5, 8, 10}`, `logBlowup = 4`, `logFinalPolyLen = 8`,
`maxLogArity = 3`, using `CompressWrapPure.rowsBudgetOfPreset`) without requiring `Pinned.keyOk`:

* **Row budgets and profiles**: `outerRowsBudget L` (`⌊roundBudget / C(L, 2)⌋`) matches
  `rowsBudgetNat`, `rowsBudgetNat8`, and `rowsBudgetNat10` at `L = 5, 8, 10`, and
  `outerSegProfile` / `outerTiling2Profile` are definitionally equal (`rfl`) to
  `Ix.Cert.ProgramBridge.segHopProfile` and `Ix.Cert.ProgramBridge.tiling2HopProfile` (plus
  `Preset.balanced` counterparts). `outerRowBudgetOk_bridge` derives `Admissible.rowBudgetOk` from
  `rowBudgetOk = 1` for arbitrary `L ∈ {5, 8, 10}` bounds.
* **Security floor parameters**: `verifyBatch_floorParams` extracts `1 ≤ logBlowup ≤ 4`,
  `1 ≤ numQueries`, and `1 ≤ maxLogArity ≤ 3` directly from `verifyBatchWithFloor 1` acceptance.
* **Unsegmented ROM and closure widths**: `mirrorKeyHasUnsegmentedRom` and
  `keyUnsegmentedRomMirrorOk` bridge `assertUnsegmentedRomShardsOk = 1` to `headers.size = 1`
  (hops 2–3), while `messages_empty_of_noRomWidths` forces `messages = #[]` when
  `Pinned.keyRomWidths k` is empty. `messagesOk_of_mirror_gen` handles both
  `keyHasUnsegmentedRom = false` (up to `2 ^ 16` shards) and `keyHasUnsegmentedRom = true`
  (single shard).
* **Preamble coverage**: `preambleCoveredOk_of_batch`, `preambleCoveredOk_seg`, and
  `preambleCoveredOk_tiling2` establish `Admissible.preambleCoveredOk` from `claimsAtMostOneOk`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark

/-! ## Pinned system and security-floor parameter extraction -/

/-- A key with a pinned system carries `stage1Pinning = true`. -/
theorem stage1Pinning_of_toPinnedSystem {k : Key} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) : k.params.stage1Pinning = true := by
  unfold Key.toPinnedSystem at hS
  split at hS
  · assumption
  · cases hS

/-- Mirror parameters of a key with a pinned system satisfy `pinning = 1`. -/
theorem mirror_pinning_of_toPinnedSystem {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) : m.params.pinning = 1 := by
  rw [hrel.1.2.2.2.2.2.2.2, stage1Pinning_of_toPinnedSystem hS]
  rfl

private theorem ite_nat01 {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  split <;> assumption

private theorem checkSecurityFloor_zero_or_one (p : SysParams) :
    checkSecurityFloor p = 0 ∨ checkSecurityFloor p = 1 := by
  unfold checkSecurityFloor
  dsimp only
  repeat (first | apply ite_nat01 | exact Or.inl rfl | exact Or.inr rfl)

private theorem assertUnsegmentedRomShardsOk_zero_or_one (cs : SysCircuitList)
    (hs : ShardHeaderList) :
    assertUnsegmentedRomShardsOk cs hs = 0 ∨ assertUnsegmentedRomShardsOk cs hs = 1 := by
  unfold assertUnsegmentedRomShardsOk
  repeat (first | apply ite_nat01 | exact Or.inl rfl | exact Or.inr rfl)

/-- Numeric bounds enforced by `checkSecurityFloor p = 1`. -/
theorem checkSecurityFloor_params {p : SysParams} (h : checkSecurityFloor p = 1) :
    1 ≤ p.logBlowup ∧ p.logBlowup ≤ 4 ∧ 1 ≤ p.numQueries ∧
      p.commitPowBits ≤ 32 ∧ p.queryPowBits ≤ 32 ∧
      (p.pinning = 1 → isInnerProvedPreset p = true ∨ isOuterPinnedProvedPreset p = true) := by
  unfold checkSecurityFloor at h
  dsimp +zetaHave only at h
  by_cases hlb : (p.logBlowup < 1 || p.logBlowup > 4) = true
  · simp only [hlb, ↓reduceIte] at h; cases h
  rw [ite_eq_right hlb] at h
  by_cases hnq : p.numQueries < 1
  · simp only [hnq, ↓reduceIte] at h; cases h
  simp only [hnq, ↓reduceIte] at h
  by_cases hpow : (p.commitPowBits > 32 || p.queryPowBits > 32) = true
  · simp only [hpow, ↓reduceIte] at h; cases h
  rw [ite_eq_right hpow] at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_true, decide_eq_false_iff_not, gt_iff_lt,
    Nat.not_lt] at hlb hnq hpow
  refine ⟨hlb.1, hlb.2, by omega, hpow.1, hpow.2, fun hp1 => ?_⟩
  by_cases h1 : (p.logBlowup * p.numQueries + p.queryPowBits < 220)
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : (if (p.logBlowup == 1) then 415 else if (p.logBlowup == 2) then 678
      else if (p.logBlowup == 3) then 830 else 912) * p.numQueries + 1000 * p.queryPowBits < 80000
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : (500 * p.logBlowup - 45) * p.numQueries + 1000 * p.queryPowBits < 128000
  · simp only [h3, ↓reduceIte] at h; cases h
  simp only [h3, ↓reduceIte] at h
  simp only [hp1, beq_self_eq_true, ↓reduceIte] at h
  by_cases hpre : (isInnerProvedPreset p || isOuterPinnedProvedPreset p) = true
  · exact Bool.or_eq_true_iff.mp hpre
  · simp [hpre] at h

/-- An accepted production shard checks the security floor and parameter bounds. -/
theorem verifyShard_floorParams {sys : SysKey} {header : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 sys header shard p input lch fch z0 pins).ok = 1) :
    sys.params.capHeight = 0 ∧ 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3 ∧
      1 ≤ sys.params.logBlowup ∧ sys.params.logBlowup ≤ 4 ∧ 1 ≤ sys.params.numQueries ∧
      checkSecurityFloor sys.params = 1 := by
  unfold verifyShardWithFloor at hok
  dsimp only at hok
  by_cases hc : (sys.params.capHeight != 0) = true
  · simp only [hc, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hc] at hok
  by_cases hma : (sys.params.maxLogArity == 0 || sys.params.maxLogArity > 3) = true
  · simp only [hma, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hma] at hok
  by_cases hbase : (sys.params.logBlowup < 1 || sys.params.numQueries < 1 ||
      sys.params.commitPowBits > 32 || sys.params.queryPowBits > 32) = true
  · simp only [hbase, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hbase] at hok
  by_cases hfl : ((1 : Nat) != 0 && checkSecurityFloor sys.params == 0) = true
  · simp only [hfl, ↓reduceIte] at hok; cases hok
  simp only [Bool.not_eq_true] at hc hma hfl
  have hfl1 : checkSecurityFloor sys.params = 1 := by
    apply (checkSecurityFloor_zero_or_one _).resolve_left
    simpa [Bool.and_eq_false_iff, beq_eq_false_iff_ne] using hfl
  obtain ⟨hlb1, hlb4, hnq1, -, -, -⟩ := checkSecurityFloor_params hfl1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, gt_iff_lt,
    Nat.not_lt] at hma
  exact ⟨by simpa [bne_eq_false_iff_eq] using hc, by omega, hma.2, hlb1, hlb4, hnq1, hfl1⟩

/-- Every accepted production batch has at least one accepted shard, so its parameters satisfy
the security-floor bounds (in particular `1 ≤ logBlowup ≤ 4` and `1 ≤ numQueries`). -/
theorem verifyBatch_floorParams {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    sys.params.capHeight = 0 ∧ 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3 ∧
      1 ≤ sys.params.logBlowup ∧ sys.params.logBlowup ≤ 4 ∧ 1 ≤ sys.params.numQueries ∧
      checkSecurityFloor sys.params = 1 := by
  obtain ⟨hn0, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hok
  have h0h : 0 < (shardHeaderListToList batch.headers).length := by
    rw [← shardHeaderListLen_eq]; omega
  have h0p : 0 < (shardProofListToList batch.proofs).length := by
    rw [← shardProofListLen_eq, hplen]; omega
  exact verifyShard_floorParams (verifyShards_at _ _ _ _ _ _ _ _ _ (by rw [hshs]; decide) 0 _ _
    (List.getElem?_eq_getElem h0h) (List.getElem?_eq_getElem h0p))

/-- Key-side parameter bounds extracted from an accepted production batch. -/
theorem verifyBatch_keyLogBlowup_le {m : SysKey} {k : Key} {mb : StarkWire.BatchProof}
    (hrel : SysKeyRel m k) (hok : (verifyBatchWithFloor 1 m mb).ok ≠ 0) :
    k.params.logBlowup ≤ 4 ∧ 1 ≤ k.params.numQueries := by
  obtain ⟨-, -, -, -, hlb4, hnq1, -⟩ := verifyBatch_floorParams hok
  exact ⟨by rw [← hrel.1.1]; exact hlb4, by rw [← hrel.1.2.2.2.2.1]; exact hnq1⟩

/-! ## Outer-hop row budgets and pinned profiles (`L ∈ {5, 8, 10}`) -/

/-- Pinned row budget at Johnson list bound `L`: `⌊roundBudget / C(L, 2)⌋`
(definitionally equal to `Ix.Cert.ProgramBridge.segRowsBudget`). -/
def outerRowsBudget (L : Nat) : Nat := Pinned.roundBudget / (L * (L - 1) / 2)

theorem outerRowsBudget_five : outerRowsBudget 5 = rowsBudgetNat := by
  rw [outerRowsBudget, Pinned.roundBudget_eq, RowBudgetSpec.rowsBudgetNat_eq]

theorem outerRowsBudget_eight : outerRowsBudget 8 = rowsBudgetNat8 := by
  rw [outerRowsBudget, Pinned.roundBudget_eq, rowsBudgetNat8]

theorem outerRowsBudget_ten : outerRowsBudget 10 = rowsBudgetNat10 := by
  rw [outerRowsBudget, Pinned.roundBudget_eq, rowsBudgetNat10]

theorem rowsBudgetOfPreset_eq_five (nq : Nat) : rowsBudgetOfPreset 2 nq = outerRowsBudget 5 :=
  outerRowsBudget_five.symm

theorem rowsBudgetOfPreset_eq_eight : rowsBudgetOfPreset 4 58 = outerRowsBudget 8 :=
  outerRowsBudget_eight.symm

theorem rowsBudgetOfPreset_eq_ten : rowsBudgetOfPreset 4 55 = outerRowsBudget 10 :=
  outerRowsBudget_ten.symm

/-- For every pinned preset (`binary`, `balanced`, `ultraZk`), the mirror's preset row budget
matches `outerRowsBudget pre.listBound`. -/
theorem rowsBudgetOfPreset_eq_of_preset {pre : Preset} {P : Profile}
    (hp : pre.pinned = true) (hfri : pre.friOk P = true) :
    rowsBudgetOfPreset P.fri.logBlowup P.fri.numQueries = outerRowsBudget pre.listBound := by
  cases pre with
  | binary =>
    simp only [Preset.friOk, Bool.and_eq_true, beq_iff_eq] at hfri
    rw [hfri.1.1.1.2]
    exact rowsBudgetOfPreset_eq_five _
  | balanced =>
    simp only [Preset.friOk, decide_eq_true_eq] at hfri
    rw [hfri]
    exact rowsBudgetOfPreset_eq_eight
  | ultraZk =>
    simp only [Preset.friOk, decide_eq_true_eq] at hfri
    rw [hfri]
    exact rowsBudgetOfPreset_eq_ten
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 =>
    simp [Preset.pinned] at hp

/-- Bounds of a segmented outer hop at list bound `L`
(definitionally equal to `Ix.Cert.ProgramBridge.segHopBounds`). -/
def outerSegBounds (key : Key) (sys : System Goldilocks Digest) (L : Nat) : BatchBounds :=
  { Pinned.aiurSizeBounds key with
    rows := outerRowsBudget L
    lookupRows := Pinned.lookupRowsBudget sys (Pinned.aiurSizeBounds key) }

/-- Profile of a segmented outer hop at `Preset.ultraZk` (`L = 10`,
definitionally equal to `Ix.Cert.ProgramBridge.segHopProfile`). -/
def outerSegProfile (key : Key) (sys : System Goldilocks Digest) : Profile where
  fri := FriParams.ultraCompact400KBZk
  bounds := outerSegBounds key sys Preset.ultraZk.listBound
  listSize := Preset.ultraZk.listBound
  zk := false
  rejectInactivePreprocessed := false
  stage1Pinning := true
  statementChecks := false

/-- Profile of a segmented outer hop at `Preset.balanced` (`L = 8`). -/
def outerSegProfileBalanced (key : Key) (sys : System Goldilocks Digest) : Profile where
  fri := FriParams.compact400KBBalanced
  bounds := outerSegBounds key sys Preset.balanced.listBound
  listSize := Preset.balanced.listBound
  zk := false
  rejectInactivePreprocessed := false
  stage1Pinning := true
  statementChecks := false

/-- Size bounds of a pinned tiling2 hop: one shard and no boundary messages
(definitionally equal to `Ix.Cert.ProgramBridge.tiling2HopSizeBounds`). -/
def outerTiling2SizeBounds (key : Key) : BatchBounds :=
  { Pinned.aiurSizeBounds key with shards := 1, messages := 0 }

/-- Bounds of a pinned tiling2 hop at list bound `L`. -/
def outerTiling2BoundsAt (key : Key) (sys : System Goldilocks Digest) (L : Nat) : BatchBounds :=
  { outerTiling2SizeBounds key with
    rows := outerRowsBudget L
    lookupRows := Pinned.lookupRowsBudget sys (outerTiling2SizeBounds key) }

/-- Bounds of a pinned tiling2 hop at `Preset.ultraZk` (`L = 10`,
definitionally equal to `Ix.Cert.ProgramBridge.tiling2HopBounds`). -/
def outerTiling2Bounds (key : Key) (sys : System Goldilocks Digest) : BatchBounds :=
  { outerTiling2SizeBounds key with
    rows := outerRowsBudget Preset.ultraZk.listBound
    lookupRows := Pinned.lookupRowsBudget sys (outerTiling2SizeBounds key) }

/-- Profile of a pinned tiling2 hop at `Preset.ultraZk` (`L = 10`,
definitionally equal to `Ix.Cert.ProgramBridge.tiling2HopProfile`). -/
def outerTiling2Profile (key : Key) (sys : System Goldilocks Digest) : Profile :=
  { outerSegProfile key sys with
    bounds := outerTiling2Bounds key sys
    rejectInactivePreprocessed := true }

/-- Profile of a pinned tiling2 hop at `Preset.balanced` (`L = 8`). -/
def outerTiling2ProfileBalanced (key : Key) (sys : System Goldilocks Digest) : Profile :=
  { outerSegProfileBalanced key sys with
    bounds := outerTiling2BoundsAt key sys Preset.balanced.listBound
    rejectInactivePreprocessed := true }

theorem outerSegProfile_multiArity (k : Key) (S : System Goldilocks Digest) :
    (outerSegProfile k S).multiArity = true := rfl

theorem outerSegProfileBalanced_multiArity (k : Key) (S : System Goldilocks Digest) :
    (outerSegProfileBalanced k S).multiArity = true := rfl

theorem outerTiling2Profile_multiArity (k : Key) (S : System Goldilocks Digest) :
    (outerTiling2Profile k S).multiArity = true := rfl

theorem outerTiling2ProfileBalanced_multiArity (k : Key) (S : System Goldilocks Digest) :
    (outerTiling2ProfileBalanced k S).multiArity = true := rfl

theorem outerSegProfile_friOk (k : Key) (S : System Goldilocks Digest) :
    Preset.ultraZk.friOk (outerSegProfile k S) = true := by
  simp [Preset.friOk, outerSegProfile]

theorem outerSegProfileBalanced_friOk (k : Key) (S : System Goldilocks Digest) :
    Preset.balanced.friOk (outerSegProfileBalanced k S) = true := by
  simp [Preset.friOk, outerSegProfileBalanced]

theorem outerTiling2Profile_friOk (k : Key) (S : System Goldilocks Digest) :
    Preset.ultraZk.friOk (outerTiling2Profile k S) = true := by
  simp [Preset.friOk, outerTiling2Profile, outerSegProfile]

theorem outerTiling2ProfileBalanced_friOk (k : Key) (S : System Goldilocks Digest) :
    Preset.balanced.friOk (outerTiling2ProfileBalanced k S) = true := by
  simp [Preset.friOk, outerTiling2ProfileBalanced, outerSegProfileBalanced]

theorem fixedItems_tiling2_le_aiur (k : Key) :
    Pinned.fixedItems (outerTiling2SizeBounds k) ≤ Pinned.fixedItems (Pinned.aiurSizeBounds k) := by
  show 1 * Pinned.MAX_SHARD_CLAIMS + 0 ≤
    MAX_BATCH_SHARDS * Pinned.MAX_SHARD_CLAIMS + 2 * MAX_CLOSURE_PAIRS
  decide

/-- Because `outerTiling2SizeBounds` shares `len` with `aiurSizeBounds` and has strictly fewer
fixed items (`1 ≤ 196608`), its lookup-row budget dominates that of `aiurSizeBounds`. -/
theorem lookupRowsBudget_aiur_le_tiling2 (k : Key) (S : System Goldilocks Digest) :
    Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤
      Pinned.lookupRowsBudget S (outerTiling2SizeBounds k) := by
  have hlen : Admissible.lenBound S (outerTiling2SizeBounds k) =
      Admissible.lenBound S (Pinned.aiurSizeBounds k) :=
    Pinned.lenBound_congr rfl
  have hfix := fixedItems_tiling2_le_aiur k
  unfold Pinned.lookupRowsBudget Pinned.itemsBudget
  rw [hlen]
  omega

/-- Generalization of `Pinned.le_lookupRowsBudget` to any Johnson list bound `L`. -/
theorem le_lookupRowsBudget_of_pinningOk {L : Nat} {B : BatchBounds}
    {S : System Goldilocks Digest} (hlen : 0 < Admissible.lenBound S B)
    (h : Admissible.pinningOk Goldilocks.order 3 L B S = true) :
    Pinned.fixedItems B ≤ Pinned.itemsBudget S B ∧
      B.lookupRows ≤ Pinned.lookupRowsBudget S B := by
  simp only [Admissible.pinningOk, Bool.and_eq_true] at h
  have hγ := (Pinned.gamma_iff_le_itemsBudget hlen).mp ((Pinned.securityOk_iff _).mp h.1.2)
  simp only [Admissible.rowItemBound] at hγ
  unfold Pinned.lookupRowsBudget Pinned.fixedItems
  omega

/-! ## General `Admissible.rowBudgetOk` bridge -/

/-- **General row-budget bridge**: for any pinned key `k` (with `k.toPinnedSystem = some S`),
mirror acceptance of `batchRowsOk`, `rowBudgetOk`, and `ld + logBlowup ≤ 32` implies CertiFRI's
`Admissible.rowBudgetOk S B pre` for any bounds `B` admitting `rowsBudgetOfPreset` rows and
`lookupRowsBudget S (aiurSizeBounds k)` lookup rows. Does not require `Pinned.keyOk`. -/
theorem outerRowBudgetOk_bridge {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    {B : BatchBounds} {mh : ShardHeaderList} {pre : BatchPreamble Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32)
    (hBrows : rowsBudgetOfPreset m.params.logBlowup m.params.numQueries ≤ B.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ B.lookupRows) :
    Admissible.rowBudgetOk S B pre = true := by
  have hpin := mirror_pinning_of_toPinnedSystem hrel hS
  have hsum := batchBudgetRows_eq_preambleRows hrel hS mh pre.headers.toList hH
    (batchRowsOk_shards _ mh 0 hrows)
  have hvc := rowBudgetOk_vectorC hpin hbud
  have hc := RowBudgetSpec.rowBudgetOk_implies_circuitBudgetOk m mh hpin k S
    (messageLenMax_eq_lenBound hrel hS) hbud
  rw [hsum] at hc
  simp only [Pinned.circuitBudgetOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h3 := Pinned.three_le_lenBound k S
  have hitems : Admissible.preambleRows (fun c => c.graph.lookups.size) S pre +
      Pinned.fixedItems (Pinned.aiurSizeBounds k) ≤
      Pinned.itemsBudget S (Pinned.aiurSizeBounds k) := by
    unfold Pinned.itemsBudget
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hc.2
  have hlr : Admissible.preambleRows (fun c => c.graph.lookups.size) S pre ≤
      Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) := by
    unfold Pinned.lookupRowsBudget
    omega
  have hr : Admissible.preambleRows (fun _ => 1) S pre ≤ B.rows := by
    have h1 := hvc.rows_le_preset
    rw [hsum] at h1
    exact Nat.le_trans h1 hBrows
  simp only [Admissible.rowBudgetOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, hr⟩, Nat.le_trans hlr hBlookup⟩
  simp only [Admissible.logDegreesOk, Array.all_eq_true', decide_eq_true_eq]
  intro h hmem ld hld
  rw [pinnedSystem_maxLogDegree hS, ← hrel.1.1]
  obtain ⟨mh', hmem', hhr⟩ := lrel_mem hH (Array.mem_toList_iff.mpr hmem)
  have hlds : natListToList mh'.logDegrees = h.logDegrees.toList := lrel_eq_iff hhr.2.2.1
  have := hlog mh' hmem' ld (natInList_of_mem (by rw [hlds]; exact Array.mem_toList_iff.mpr hld))
  omega

/-- Row-budget bridge specialized to any pinned preset `pre ∈ {binary, balanced, ultraZk}`. -/
theorem outerRowBudgetOk_preset {pre : Preset} {P : Profile} {m : SysKey} {k : Key}
    {S : System Goldilocks Digest} {mh : ShardHeaderList} {pb : BatchPreamble Goldilocks Digest}
    (hpre : pre.pinned = true) (hfriP : pre.friOk P = true) (hfriS : S.fri = P.fri)
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pb.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32)
    (hBrows : outerRowsBudget pre.listBound ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows) :
    Admissible.rowBudgetOk S P.bounds pb = true := by
  have hfk := toPinnedSystem_fri hS
  have hlb : m.params.logBlowup = P.fri.logBlowup := by
    rw [hrel.1.1, ← hfriS, hfk]; rfl
  have hnq : m.params.numQueries = P.fri.numQueries := by
    rw [hrel.1.2.2.2.2.1, ← hfriS, hfk]; rfl
  refine outerRowBudgetOk_bridge hrel hS hH hrows hbud hlog ?_ hBlookup
  rw [hlb, hnq, rowsBudgetOfPreset_eq_of_preset hpre hfriP]
  exact hBrows

/-- Row-budget bridge for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem outerRowBudgetOk_seg {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    {mh : ShardHeaderList} {pb : BatchPreamble Goldilocks Digest}
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pb.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Admissible.rowBudgetOk S (outerSegProfile k S).bounds pb = true :=
  outerRowBudgetOk_preset (pre := .ultraZk) (P := outerSegProfile k S) rfl
    (outerSegProfile_friOk k S) hfriS hrel hS hH hrows hbud hlog (Nat.le_refl _) (Nat.le_refl _)

/-- Row-budget bridge for `outerSegProfileBalanced k S` (`Preset.balanced`, `L = 8`). -/
theorem outerRowBudgetOk_segBalanced {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    {mh : ShardHeaderList} {pb : BatchPreamble Goldilocks Digest}
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pb.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Admissible.rowBudgetOk S (outerSegProfileBalanced k S).bounds pb = true :=
  outerRowBudgetOk_preset (pre := .balanced) (P := outerSegProfileBalanced k S) rfl
    (outerSegProfileBalanced_friOk k S) hfriS hrel hS hH hrows hbud hlog (Nat.le_refl _)
    (Nat.le_refl _)

/-- Row-budget bridge for `outerTiling2Profile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem outerRowBudgetOk_tiling2 {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    {mh : ShardHeaderList} {pb : BatchPreamble Goldilocks Digest}
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pb.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Admissible.rowBudgetOk S (outerTiling2Profile k S).bounds pb = true :=
  outerRowBudgetOk_preset (pre := .ultraZk) (P := outerTiling2Profile k S) rfl
    (outerTiling2Profile_friOk k S) hfriS hrel hS hH hrows hbud hlog (Nat.le_refl _)
    (lookupRowsBudget_aiur_le_tiling2 k S)

/-- Row-budget bridge for `outerTiling2ProfileBalanced k S` (`Preset.balanced`, `L = 8`). -/
theorem outerRowBudgetOk_tiling2Balanced {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    {mh : ShardHeaderList} {pb : BatchPreamble Goldilocks Digest}
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pb.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Admissible.rowBudgetOk S (outerTiling2ProfileBalanced k S).bounds pb = true :=
  outerRowBudgetOk_preset (pre := .balanced) (P := outerTiling2ProfileBalanced k S) rfl
    (outerTiling2ProfileBalanced_friOk k S) hfriS hrel hS hH hrows hbud hlog (Nat.le_refl _)
    (lookupRowsBudget_aiur_le_tiling2 k S)

/-! ## Unsegmented ROM, empty closure widths, and message policy -/

/-- Computable key-only parity check: whenever `Pinned.keyHasUnsegmentedRom k` is `true`, the
mirror's `circuitHasUnsegmentedRom` (`WireBridge.mirrorKeyHasUnsegmentedRom` from `UnsegRomMirror`)
also fires on `k`. `rfl`-invariant under changing `preprocessedCommit`. -/
def keyUnsegmentedRomMirrorOk (k : Key) : Bool :=
  !Pinned.keyHasUnsegmentedRom k || mirrorKeyHasUnsegmentedRom k

theorem keyUnsegmentedRomMirrorOk_of_keyUnsegRomMirrorOkOfKey {k : Key}
    (h : keyUnsegRomMirrorOkOfKey k = true) : keyUnsegmentedRomMirrorOk k = true := by
  unfold keyUnsegmentedRomMirrorOk
  cases hnat : Pinned.keyHasUnsegmentedRom k
  · rfl
  · simp [(keyUnsegRomMirrorOkOfKey_spec h).2 hnat]

theorem mirrorKeyHasUnsegmentedRom_with_commit (k : Key) (pc : Option (Array Digest)) :
    mirrorKeyHasUnsegmentedRom { k with preprocessedCommit := pc } =
      mirrorKeyHasUnsegmentedRom k := rfl

theorem keyUnsegmentedRomMirrorOk_with_commit (k : Key) (pc : Option (Array Digest)) :
    keyUnsegmentedRomMirrorOk { k with preprocessedCommit := pc } =
      keyUnsegmentedRomMirrorOk k := rfl

theorem sysHasUnsegmentedRom_eq_mirror {m : SysKey} {k : Key} (hrel : SysKeyRel m k) :
    sysHasUnsegmentedRom m.circuits = mirrorKeyHasUnsegmentedRom k :=
  sysHasUnsegmentedRom_eq_of_rel hrel

/-- An accepted mirror batch passes `assertUnsegmentedRomShardsOk`. -/
theorem verifyBatch_unsegmentedRomOk {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    assertUnsegmentedRomShardsOk sys.circuits batch.headers = 1 := by
  refine (assertUnsegmentedRomShardsOk_zero_or_one _ _).resolve_left fun h0 => hok ?_
  simp [CompressWrapPure.verifyBatchWithFloor, h0]

/-- When `mirrorKeyHasUnsegmentedRom k = true`, `assertUnsegmentedRomShardsOk = 1` forces a single
shard (`headers.size = 1`). -/
theorem headers_size_one_of_mirrorUnsegmentedRom {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    {mh : ShardHeaderList} {hs : Array (Stark.ShardHeader Goldilocks Digest)}
    (hH : LRel HeaderRel (shardHeaderListToList mh) hs.toList)
    (hunseg : assertUnsegmentedRomShardsOk m.circuits mh = 1)
    (hmk : mirrorKeyHasUnsegmentedRom k = true) : hs.size = 1 := by
  unfold assertUnsegmentedRomShardsOk at hunseg
  rw [sysHasUnsegmentedRom_eq_mirror hrel, hmk] at hunseg
  by_cases h1 : (shardHeaderListLen mh == 1) = true
  · simp only [beq_iff_eq, shardHeaderListLen_eq] at h1
    rw [← Array.length_toList, ← hH.length_eq, h1]
  · simp [h1] at hunseg

/-- When `Pinned.keyRomWidths k` is empty (under `keyRomWidthsMirrorOk`), the mirror's closure
width check forces zero boundary messages (`msgs = #[]`). -/
theorem messages_empty_of_noRomWidths {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hrom : keyRomWidthsMirrorOk k = true) (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    {ms : BatchMessageList} {msgs : Array (Stark.BatchMessage Goldilocks)} {shards : Nat}
    (hmr : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (hw : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).fst ≠ 0)
    (hcount : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).snd ≤
      shards * natListLen (systemRomWidths m.circuits)) : msgs = #[] := by
  have hsz0 : (Pinned.keyRomWidths k).size = 0 := by simpa [Array.isEmpty] using hempty
  have hlenW := (systemRomWidths_subset_keyRomWidths hrel hrom).2
  have hw0 : natListLen (systemRomWidths m.circuits) = 0 := by rw [natListLen_eq]; omega
  obtain ⟨hsnd, -⟩ := closureWidths_spec ms (systemRomWidths m.circuits) 0 hw
  rw [hw0, Nat.mul_zero, hsnd, Nat.zero_add] at hcount
  apply Array.eq_empty_of_size_eq_zero
  rw [← Array.length_toList, ← hmr.length_eq]
  cases ms with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => simp [assertClosureWidthsLoop] at hw
    | cons _ _ => simp [batchMessageListToList] at hcount

theorem decodeMessages_empty : Wire.decodeMessages (Wire.encodeMessages #[]) = some #[] :=
  decodeMessages_encodeMessages #[] ⟨by decide, fun _ h => by simp at h⟩

theorem proofMessagesBytes_eq_empty {pb : ByteArray} {a : PinnedBatch}
    (ha : decodeBatchPinned pb = some a) (hm : a.batch.preamble.messages = #[]) :
    Pinned.proofMessagesBytes pb = Wire.encodeMessages #[] := by
  simp [Pinned.proofMessagesBytes, Wire.pinnedBatchMessagesOf, ha, hm]

/-- **Generalized message policy**: replaces `keyHasUnsegmentedRom k = false` with
`keyHasUnsegmentedRom k = true → shards = 1`, covering both segmented (`false`) and unsegmented
(`true`, single-shard) keys. -/
theorem messagesOk_of_mirror_gen {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    {ms : BatchMessageList} {msgs : Array (Stark.BatchMessage Goldilocks)} {shards : Nat}
    (hunseg1 : Pinned.keyHasUnsegmentedRom k = true → shards = 1)
    (hmr : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (hB : ∀ mm ∈ batchMessageListToList ms, MsgB mm)
    (hpairs : assertClosurePairs ms u64Zero u64Zero 0 = 1)
    (hw : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).fst ≠ 0)
    (hcount : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).snd ≤
      shards * natListLen (systemRomWidths m.circuits)) :
    Pinned.messagesOk k shards msgs = true := by
  cases hu : Pinned.keyHasUnsegmentedRom k with
  | false =>
    exact messagesOk_of_mirror hrel hrom hnomem hu hmr hB hpairs hw hcount
  | true =>
    have hs1 := hunseg1 hu
    have hlen : (batchMessageListToList ms).length = msgs.size := hmr.length_eq
    obtain ⟨hsub, hlenW⟩ := systemRomWidths_subset_keyRomWidths hrel hrom
    obtain ⟨hsnd, hpull⟩ := closureWidths_spec ms (systemRomWidths m.circuits) 0 hw
    have hixr : LRel IxMessageRel (batchMessageListToList ms) (msgs.map toIxMessage).toList := by
      rw [Array.toList_map]
      clear hlen hsnd hpull hB hpairs
      generalize batchMessageListToList ms = l at hmr ⊢
      generalize msgs.toList = l' at hmr ⊢
      induction l generalizing l' with
      | nil => cases l' with
        | nil => trivial
        | cons _ _ => exact absurd hmr id
      | cons x xs ih => cases l' with
        | nil => exact absurd hmr id
        | cons y ys => exact ⟨hmr.1, ih ys hmr.2⟩
    have hcp := checkClosurePairs_of_assert hixr hB hpairs
    unfold Pinned.messagesOk
    simp only [hs1, hnomem, beq_self_eq_true, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hcp, ?_⟩, fun i hi => ?_⟩
    · rw [← hlen]
      rw [hsnd, hs1, natListLen_eq] at hcount
      omega
    · rw [← hlen] at hi
      obtain ⟨pull, hp, pc, pw, pa, hpa, hnat⟩ := hpull i hi
      obtain ⟨b, hb, hrb⟩ := lrel_getElem? hmr hp
      rw [Array.getElem?_toList] at hb
      have hargs := hrb.1
      rw [hpa] at hargs
      obtain ⟨c, w, a, hba, -, hrw, -⟩ := words3_of hargs
      rw [glValBytes_of_rel hrw] at hnat
      have hmem := hsub _ (mem_of_natInList hnat)
      have hx : msgs[2 * i]?.bind (fun x => x.args[1]?) = some w := by
        rw [hb]; show b.args[1]? = some w; rw [hba]; rfl
      rw [hx]
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hmem)

/-- `Pinned.powWitnessesOk` matches `Profile.powWitnessesCanonical` whenever `S.fri = P.fri`. -/
theorem powWitnessesCanonical_of_powWitnessesOk {P : Profile} {k : Key}
    {S : System Goldilocks Digest} {b : Batch}
    (hS : k.toPinnedSystem = some S) (hfri : S.fri = P.fri)
    (hpow : Pinned.powWitnessesOk k.params b = true) :
    P.powWitnessesCanonical b = true := by
  have hfk := toPinnedSystem_fri hS
  have hcp : P.fri.commitPowBits = k.params.commitPowBits := by rw [← hfri, hfk]; rfl
  have hqp : P.fri.queryPowBits = k.params.queryPowBits := by rw [← hfri, hfk]; rfl
  have hz : Goldilocks.zero = (0 : Goldilocks) := Goldilocks.toNat_injective (by
    rw [Goldilocks.toNat_zero]; rfl)
  simpa only [Profile.powWitnessesCanonical, Pinned.powWitnessesOk, hcp, hqp, hz] using hpow

/-! ## Generalized claims bound (`Admissible.preambleCoveredOk`) -/

/-- CertiFRI's size check of a preamble against arbitrary batch bounds `B`. -/
def outerPreambleClaimsOk (B : BatchBounds) (pre : BatchPreamble Goldilocks Digest) : Bool :=
  Admissible.preambleCoveredOk B pre

theorem outerPreambleClaimsOk_two_claims (B : BatchBounds) (hB : B.claims = 1) :
    outerPreambleClaimsOk B preambleTwoClaims = false := by
  simp [outerPreambleClaimsOk, Admissible.preambleCoveredOk, preambleTwoClaims,
    headerTwoClaims, hB]

/-- **Generalized preamble coverage**: from `claimsAtMostOneOk` on the mirror batch's claims and
`assertClosurePairs = 1`, derive `Admissible.preambleCoveredOk B pre` for any bounds `B`
covering the shard count, `1` claim per shard, the message count, and `max 3 (maxLookupLen k)`. -/
theorem preambleCoveredOk_of_batch {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    {mb : StarkWire.BatchProof} {pre : BatchPreamble Goldilocks Digest}
    (hH : LRel HeaderRel (shardHeaderListToList mb.headers) pre.headers.toList)
    (hM : LRel MessageRel (batchMessageListToList mb.messages) pre.messages.toList)
    (hone : claimsAtMostOneOk m (CompressWrapPure.batchClaims mb.headers) = 1)
    (hpairs : assertClosurePairs mb.messages u64Zero u64Zero 0 = 1)
    {B : BatchBounds} (hSh : pre.headers.size ≤ B.shards) (hCl : 1 ≤ B.claims)
    (hMsg : pre.messages.size ≤ B.messages) (hLen : max 3 (Pinned.maxLookupLen k) ≤ B.len) :
    Admissible.preambleCoveredOk B pre = true := by
  obtain ⟨hA1, hAl⟩ := claimsRel_le hone (claimsRel_batchClaims _ _ hH)
  rw [messageLenMax_eq_maxLookupLen hrel] at hAl
  have hargs := assertClosurePairs_args _ _ _ _ hpairs
  simp only [Admissible.preambleCoveredOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨hSh, fun i hi => ?_⟩, hMsg⟩, fun i hi => ?_⟩
  · have hx := headers_of_flatMap_le hA1 hAl _ (Array.getElem_mem_toList hi)
    exact ⟨Nat.le_trans hx.1 hCl, fun j hj => Nat.le_trans (hx.2 _ (Array.getElem_mem_toList hj)) hLen⟩
  · obtain ⟨mm, hmm, hmrel⟩ := lrel_mem hM (Array.getElem_mem_toList hi)
    obtain ⟨x, y, z, hxyz⟩ := hargs mm hmm
    rw [wordsRel_size hmrel.1, hxyz]
    simp only [u64ListToList, List.length_cons, List.length_nil]
    omega

/-- Segmented-hop preamble coverage (`outerSegBounds k S L`, up to `2 ^ 16` shards). -/
theorem preambleCoveredOk_seg {m : SysKey} {k : Key} {S : System Goldilocks Digest} {L : Nat}
    (hrel : SysKeyRel m k) {mb : StarkWire.BatchProof} {pre : BatchPreamble Goldilocks Digest}
    (hvb : (verifyBatchWithFloor 1 m mb).ok ≠ 0)
    (hH : LRel HeaderRel (shardHeaderListToList mb.headers) pre.headers.toList)
    (hM : LRel MessageRel (batchMessageListToList mb.messages) pre.messages.toList)
    (hone : claimsAtMostOneOk m (CompressWrapPure.batchClaims mb.headers) = 1) :
    Admissible.preambleCoveredOk (outerSegBounds k S L) pre = true := by
  obtain ⟨-, hn65, -⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨hpairs, -⟩ := verifyBatch_messageChecks hvb
  have hmlen := assertClosurePairs_len _ _ _ 0 (by decide) hpairs
  refine preambleCoveredOk_of_batch hrel hH hM hone hpairs ?_ (Nat.le_refl 1) ?_ (Nat.le_refl _)
  · rw [← Array.length_toList, ← hH.length_eq, ← shardHeaderListLen_eq]
    simpa [outerSegBounds, Pinned.aiurSizeBounds, MAX_BATCH_SHARDS] using hn65
  · rw [← Array.length_toList, ← hM.length_eq]
    simp only [outerSegBounds, Pinned.aiurSizeBounds, MAX_CLOSURE_PAIRS]
    omega

/-- Tiling2-hop preamble coverage (`outerTiling2BoundsAt k S L`, 1 shard and 0 messages). -/
theorem preambleCoveredOk_tiling2 {m : SysKey} {k : Key} {S : System Goldilocks Digest} {L : Nat}
    (hrel : SysKeyRel m k) {mb : StarkWire.BatchProof} {pre : BatchPreamble Goldilocks Digest}
    (hvb : (verifyBatchWithFloor 1 m mb).ok ≠ 0)
    (hH : LRel HeaderRel (shardHeaderListToList mb.headers) pre.headers.toList)
    (hM : LRel MessageRel (batchMessageListToList mb.messages) pre.messages.toList)
    (hone : claimsAtMostOneOk m (CompressWrapPure.batchClaims mb.headers) = 1)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true) :
    Admissible.preambleCoveredOk (outerTiling2BoundsAt k S L) pre = true ∧
      pre.headers.size = 1 ∧ pre.messages = #[] := by
  obtain ⟨hpairs, hw, hcount⟩ := verifyBatch_messageChecks hvb
  have hs1 := headers_size_one_of_mirrorUnsegmentedRom hrel hH (verifyBatch_unsegmentedRomOk hvb) hmk
  have hm0 := messages_empty_of_noRomWidths hrel hrom hempty hM hw hcount
  refine ⟨preambleCoveredOk_of_batch hrel hH hM hone hpairs ?_ (Nat.le_refl 1) ?_ (Nat.le_refl _),
    hs1, hm0⟩
  · simp [outerTiling2BoundsAt, outerTiling2SizeBounds, hs1]
  · simp [outerTiling2BoundsAt, outerTiling2SizeBounds, hm0]

/-! ## Outer-hop batch policy from root acceptance -/

/-- **Outer-hop batch policy from `verifyRootBytesWithFloor 1`** without requiring `Pinned.keyOk`.
Covers both `keyHasUnsegmentedRom = false` (up to `2 ^ 16` shards) and `keyHasUnsegmentedRom = true`
(enforcing `headers.size = 1` via `assertUnsegmentedRomShardsOk`). -/
theorem verifyRootBytesWithFloor_outerPolicy
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hpin : k.params.stage1Pinning = true)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a ∧
      Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
      Pinned.batchRowsOk k a.batch.preamble = true ∧
      Pinned.powWitnessesOk k.params a.batch = true ∧
      Wire.decodeMessages (Pinned.proofMessagesBytes pb) = some a.batch.preamble.messages ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨hrows, -, -⟩ := verifyBatch_rowChecks hvb
  obtain ⟨hpairs, hw, hcount⟩ := verifyBatch_messageChecks hvb
  have hH := hrelB.1.1
  have hlenH : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := hH.length_eq
  have hmsg : Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_mirror_gen hrel (keyRomWidthsMirrorOk_of_rowWeights hwt) hnomem
      (fun hu => ?_) hrelB.1.2.1 (readBatchProof_messagesBytes 1 _)
      hpairs hw ?_
    · have hmk : mirrorKeyHasUnsegmentedRom k = true := by
        simpa [keyUnsegmentedRomMirrorOk, hu] using hunsegOk
      exact headers_size_one_of_mirrorUnsegmentedRom hrel hH (verifyBatch_unsegmentedRomOk hvb) hmk
    · rw [← hlenH, ← shardHeaderListLen_eq]; exact hcount
  have hrw := batchRowsOk_bridge hrel hwt hH hrows
  have hpow := powWitnessesOk_bridge hrel hrelB.1.2.2 (verifyBatch_pow hvb)
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  refine ⟨a, ha, hrelB, hmsg, hrw, hpow, hdm, ?_⟩
  unfold Pinned.batchPolicyOk
  rw [hdm, ha]
  simp [hmsg, hrw, hpow]

end WireBridge
