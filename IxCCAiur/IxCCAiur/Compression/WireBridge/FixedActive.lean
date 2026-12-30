import IxCCAiur.Compression.WireBridge.Active
import IxCCAiur.Compression.CompressWrapCoreSpec

/-! # Every shard activates every circuit with a fixed trace (`WireBridge.FixedActive`)

CertiFRI's profile for Ix (`rejectInactivePreprocessed`) asks `Admissible.fixedActiveOk`: in every
header, every circuit with a fixed trace (a preprocessed index or a nonzero fixed height) is
active. The mirror checks the same of every shard proof while selecting its active circuits:
`selectActiveCircuits` rejects an inactive circuit with a nonzero fixed height,
`selectActivePrep` an inactive circuit with a preprocessed index, and `verifyShardWithFloor`
requires the header's bitmap to be the proof's.

`fixedActive_of_select` is the per-shard statement; `fixedActiveOk_bridge` gives CertiFRI's
`fixedActiveOk` for the preamble of a batch whose every shard the mirror accepts.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The mirror's selection of the active circuits accepts only bitmaps with one bit per circuit
that leave no circuit with a fixed trace inactive. -/
theorem fixedActive_of_select :
    ∀ (ms : SysCircuitList) (mi : OptIdxList) (ma : NatList) (kcs : List KeyCircuit)
      (kis : List (Option Nat)) (bs : List Bool),
      LRel CircuitRel (sysCircuitListToList ms) kcs → LRel IdxRel (optIdxListToList mi) kis →
      LRel BitRel (natListToList ma) bs →
      (selectActiveCircuits ms ma).ok = 1 → (selectActivePrep mi ma).ok = 1 →
      bs.length = kcs.length ∧
        ∀ j, j < kcs.length → bs.getD j false = true ∨
          (kis.getD j none = none ∧ (kcs.getD j default).preprocessedHeight = 0)
  | .nil, mi, ma, kcs, kis, bs, hc, hi, hb, hsc, hsp => by
    cases kcs with
    | cons _ _ => simp [sysCircuitListToList, LRel] at hc
    | nil =>
      cases ma with
      | cons _ _ => simp [selectActiveCircuits] at hsc
      | nil =>
        cases bs with
        | cons _ _ => simp [natListToList, LRel] at hb
        | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
  | .cons c cs, mi, ma, kcs, kis, bs, hc, hi, hb, hsc, hsp => by
    cases kcs with
    | nil => simp [sysCircuitListToList, LRel] at hc
    | cons kc kcs =>
    cases ma with
    | nil => simp [selectActiveCircuits] at hsc
    | cons b arest =>
    cases bs with
    | nil => simp [natListToList, LRel] at hb
    | cons bb bs =>
    cases mi with
    | nil => simp [selectActivePrep] at hsp
    | cons pi ps =>
    cases kis with
    | nil => simp [optIdxListToList, LRel] at hi
    | cons ki kis =>
    obtain ⟨hcr, hcs⟩ := hc
    obtain ⟨hir, his⟩ := hi
    obtain ⟨hbb, hbs⟩ := hb
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      simp only [selectActiveCircuits, beq_self_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      rename_i hph
      cases pi with
      | someIdx _ => simp [selectActivePrep] at hsp
      | noIdx =>
      simp only [selectActivePrep, beq_self_eq_true, ↓reduceIte] at hsp
      obtain ⟨hl, ih⟩ := fixedActive_of_select cs ps arest kcs kis bs hcs his hbs hsc hsp
      refine ⟨by simp [hl], fun j hj => ?_⟩
      cases j with
      | zero =>
        right
        cases ki with
        | some _ => simp [IdxRel] at hir
        | none =>
          refine ⟨rfl, ?_⟩
          have : c.prepHeight = 0 := by simpa using hph
          simpa [hcr.2.2.1] using this
      | succ j => simpa using ih j (by simpa using hj)
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      simp only [selectActiveCircuits, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsc
      simp only [selectActivePrep, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsp
      obtain ⟨hl, ih⟩ := fixedActive_of_select cs ps arest kcs kis bs hcs his hbs hsc hsp
      refine ⟨by simp [hl], fun j hj => ?_⟩
      cases j with
      | zero => left; rfl
      | succ j => simpa using ih j (by simpa using hj)

private theorem ite_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem selectActiveCircuits_ok01 : ∀ (ms : SysCircuitList) (ma : NatList),
    (selectActiveCircuits ms ma).ok = 0 ∨ (selectActiveCircuits ms ma).ok = 1
  | .nil, ma => by cases ma <;> simp [selectActiveCircuits]
  | .cons c cs, .nil => by simp [selectActiveCircuits]
  | .cons c cs, .cons b arest => by
    simp only [selectActiveCircuits]
    split
    · split
      · exact Or.inl rfl
      · exact selectActiveCircuits_ok01 cs arest
    · exact selectActiveCircuits_ok01 cs arest

theorem selectActivePrep_ok01 : ∀ (mi : OptIdxList) (ma : NatList),
    (selectActivePrep mi ma).ok = 0 ∨ (selectActivePrep mi ma).ok = 1
  | .nil, ma => by cases ma <;> simp [selectActivePrep]
  | .cons p ps, .nil => by simp [selectActivePrep]
  | .cons p ps, .cons b arest => by
    simp only [selectActivePrep]
    split
    · cases p
      · exact selectActivePrep_ok01 ps arest
      · exact Or.inl rfl
    · exact selectActivePrep_ok01 ps arest

/-- An accepted shard: the active circuits were selected, and the header's bitmap is the
proof's. -/
theorem verifyShard_select {e : Nat} {sys : SysKey} {header : StarkWire.ShardHeader} {shard : Nat}
    {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e sys header shard proof input lch fch z0 pins).ok = 1) :
    (selectActiveCircuits sys.circuits proof.active).ok = 1 ∧
      (selectActivePrep sys.prepIndices proof.active).ok = 1 ∧ header.active = proof.active := by
  unfold verifyShardWithFloor at hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨hacp, hok⟩ := ite_ok hok
  obtain ⟨-, hok⟩ := ite_ok hok
  obtain ⟨hactEq, -⟩ := ite_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hacp
  refine ⟨(selectActiveCircuits_ok01 _ _).resolve_left hacp.1,
    (selectActivePrep_ok01 _ _).resolve_left hacp.2, ?_⟩
  exact (CompressWrapSpec.assertSameNatList_eq_one_iff _ _).mp
    ((CompressWrapSpec.assertSameNatList_zero_or_one _ _).resolve_left
      (by simpa [beq_iff_eq] using hactEq))

/-- `hasFixed` of a key's pinned system, at a circuit of the key. -/
theorem hasFixed_eq {k : Key} {sys : System Goldilocks Digest} (hs : k.toPinnedSystem = some sys)
    {ci : Nat} (hci : ci < k.circuits.size) :
    Admissible.hasFixed sys ci =
      ((k.preprocessedIndices.toList.getD ci none).isSome ||
        (k.circuits.toList.getD ci default).preprocessedHeight != 0) := by
  obtain ⟨hsc, hsi⟩ := toPinnedSystem_fields hs
  unfold Admissible.hasFixed
  rw [hsc, hsi, circuits_getD_map hci]
  simp [KeyCircuit.toCircuit, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **One header**: if the mirror selected the active circuits of a shard proof with the header's
bitmap, the header leaves no circuit with a fixed trace inactive. -/
theorem fixedActive_header {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys) {ma : NatList}
    {h : Stark.ShardHeader Goldilocks Digest} (hb : LRel BitRel (natListToList ma) h.active.toList)
    (hsc : (selectActiveCircuits m.circuits ma).ok = 1)
    (hsp : (selectActivePrep m.prepIndices ma).ok = 1) :
    ((List.range sys.circuits.size).all fun ci =>
      h.active.getD ci false || !Admissible.hasFixed sys ci) = true := by
  obtain ⟨-, hall⟩ := fixedActive_of_select m.circuits m.prepIndices ma k.circuits.toList
    k.preprocessedIndices.toList h.active.toList hrel.2.1 hrel.2.2.2 hb hsc hsp
  obtain ⟨hsc', -⟩ := toPinnedSystem_fields hs
  rw [List.all_eq_true]
  intro ci hci
  rw [List.mem_range, hsc', Array.size_map] at hci
  rw [hasFixed_eq hs hci]
  rcases hall ci (by simpa using hci) with ha | ⟨hn, hz⟩
  · have : h.active.getD ci false = true := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD]
      exact ha
    simp [this]
  · simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList] at hn hz
    simp [hn, hz]

/-- **The preamble of a batch**: if the mirror accepts every shard of a batch, one proof per
header, CertiFRI's `fixedActiveOk` holds of the related headers. -/
theorem fixedActiveOk_bridge {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys) {e : Nat} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl)
      (hl : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel (shardHeaderListToList headers) hl →
      (verifyShardsWithFloor e m headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      (hl.all fun h => (List.range sys.circuits.size).all fun ci =>
        h.active.getD ci false || !Admissible.hasFixed sys ci) = true
  | .nil, _, _, _, _, _, _, _, _, [], _, _ => rfl
  | .nil, _, _, _, _, _, _, _, _, _ :: _, hh, _ => by simp [shardHeaderListToList, LRel] at hh
  | .cons _ _, _, _, _, _, _, _, _, _, [], hh, _ => by simp [shardHeaderListToList, LRel] at hh
  | .cons h hrest, proofs, pinned, shard, input, lch, fch, z0, acc, ha :: hl, hh, hok => by
    obtain ⟨hha, hhr⟩ := hh
    cases proofs with
    | nil => simp [verifyShardsWithFloor] at hok
    | cons p prest =>
    unfold verifyShardsWithFloor at hok
    dsimp only at hok
    split at hok
    · cases hok
    rename_i hr0
    have hr1 : (verifyShardWithFloor e m h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
      (CompressWrapSpec.verifyShardWithFloor_ok_zero_or_one e m h shard p input lch fch z0
        (nextPins pinned)).resolve_left (by simpa using hr0)
    obtain ⟨hsc, hsp, hact⟩ := verifyShard_select hr1
    rw [← hact] at hsc hsp
    have hone := fixedActive_header hrel hs hha.1 hsc hsp
    have ih := fixedActiveOk_bridge hrel hs hrest prest _ _ _ _ _ _ _ hl hhr hok
    simp only [List.all_cons, hone, Bool.true_and]
    exact ih

/-- **`Admissible.fixedActiveOk` from the mirror**, in CertiFRI's form. -/
theorem fixedActiveOk_of_verifyShards {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys) {e : Nat}
    {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound} {shard : Nat}
    {input : ByteList} {lch fch z0 acc : ExtGl} {pre : BatchPreamble Goldilocks Digest}
    (hh : LRel HeaderRel (shardHeaderListToList headers) pre.headers.toList)
    (hok : (verifyShardsWithFloor e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    Admissible.fixedActiveOk sys pre = true := by
  unfold Admissible.fixedActiveOk
  rw [← Array.all_toList]
  exact fixedActiveOk_bridge hrel hs headers proofs pinned shard input lch fch z0 acc
    pre.headers.toList hh hok

end WireBridge
