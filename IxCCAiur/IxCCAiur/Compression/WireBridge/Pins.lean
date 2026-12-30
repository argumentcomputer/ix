import IxCCAiur.Compression.WireBridge.Active
import IxCCAiur.Compression.WireBridge.ExtModel

/-! # The claimed values at `z₀` (`WireBridge.Pins`)

Under stage-1 pinning both verifiers check the layout of the claimed values at `z₀` against the
headers and the point `z₀` itself against every shard.

* **Layout.** The mirror's `pinsOk` walks the headers with the claimed values of each shard, and
  `shardPinsOk` walks the circuits with the bitmap, taking one row of `pinnedWidth` values per
  active circuit. CertiFRI's `Stark.pinsOk` and `Stark.shardPinsOk` state the same through
  `activeIndices`. `pinsOk_bridge`: the mirror's acceptance gives CertiFRI's, for the claimed
  values related by `RoundRel` and the headers by `HeaderRel`, when every header's bitmap has one
  bit per circuit (as `verifyShardWithFloor` checks of the bitmap of every shard proof and its
  header). The mirror reads no bit past the last circuit; CertiFRI would ask a row for a set bit
  there.
* **The point.** The mirror's `pinningPointOk` checks `z₀ ≠ 0` and, for every distinct log height
  `k` of the shard, `z₀ ^ (2 ^ k) ≠ 1` and `(z₀ / 7) ^ (2 ^ (k + logBlowup)) ≠ 1`; CertiFRI's
  `Stark.pinningPointOk` checks the same for the height of every active circuit
  (`pinningPointOk_bridge`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Layout -/

/-- The mirror's number of claimed values for each circuit, in order. -/
def mirrorWidths : SysCircuitList → OptIdxList → List Nat
  | .cons c cs, .cons pi ps => CompressWrapPure.pinnedWidth c pi :: mirrorWidths cs ps
  | _, _ => []

theorem mirrorWidths_getD : ∀ (ms : SysCircuitList) (mi : OptIdxList) (kcs : List KeyCircuit)
    (kis : List (Option Nat)),
    LRel CircuitRel (sysCircuitListToList ms) kcs → LRel IdxRel (optIdxListToList mi) kis →
    kis.length = kcs.length →
    ∀ ci, ci < kcs.length →
      (mirrorWidths ms mi).getD ci 0 =
        (if (kis.getD ci none).isSome then (kcs.getD ci default).preprocessedWidth else 0)
          + (kcs.getD ci default).mainWidth
  | .nil, _, [], _, _, _, _, ci, hci => by simp at hci
  | .cons _ _, _, [], _, hc, _, _, _, _ => by simp [sysCircuitListToList, LRel] at hc
  | .nil, _, _ :: _, _, hc, _, _, _, _ => by simp [sysCircuitListToList, LRel] at hc
  | .cons c cs, .nil, kc :: kcs, kis, _, hi, hlen, _, _ => by
    cases kis with
    | nil => simp at hlen
    | cons _ _ => simp [optIdxListToList, LRel] at hi
  | .cons c cs, .cons pi ps, kc :: kcs, kis, hc, hi, hlen, ci, hci => by
    cases kis with
    | nil => simp [optIdxListToList, LRel] at hi
    | cons ki kis =>
      obtain ⟨hcr, hcs⟩ := hc
      obtain ⟨hir, his⟩ := hi
      cases ci with
      | zero =>
        simp only [mirrorWidths, List.getD_cons_zero]
        cases pi <;> cases ki <;> simp_all [IdxRel, CircuitRel, CompressWrapPure.pinnedWidth]
      | succ ci =>
        simp only [mirrorWidths, List.getD_cons_succ]
        exact mirrorWidths_getD cs ps kcs kis hcs his (by simpa using hlen) ci
          (by simpa using hci)

/-- **The mirror's layout of one shard's claimed values**, as an `actAll` check: from position
`i` of the circuits and rank `p` of the rows. -/
theorem shardPinsOk_mirror (Wfull : List Nat) (A : Array (Array GoldilocksExt3)) :
    ∀ (ms : SysCircuitList) (mi : OptIdxList) (ma : NatList) (rows : ExtGlListList)
      (bs : List Bool) (i p : Nat),
      LRel BitRel (natListToList ma) bs →
      (natListToList ma).length = (sysCircuitListToList ms).length →
      mirrorWidths ms mi = Wfull.drop i →
      LRel ExtListRel (extGlListListToList rows) (A.toList.drop p) →
      p ≤ A.size →
      CompressWrapPure.shardPinsOk ms mi ma rows = 1 →
      actAll (fun ci pos => (A.getD pos #[]).size == Wfull.getD ci 0) bs i p = true ∧
        A.size = p + (actList bs i).length
  | .nil, mi, ma, rows, bs, i, p, hb, hlen, _, hr, hp, h => by
    cases rows with
    | cons _ _ => simp [CompressWrapPure.shardPinsOk] at h
    | nil =>
      have hma : natListToList ma = [] := by simpa [sysCircuitListToList] using hlen
      rw [hma] at hb
      cases bs with
      | cons _ _ => simp [LRel] at hb
      | nil =>
        have hd : A.toList.drop p = [] := by
          cases hdr : A.toList.drop p with
          | nil => rfl
          | cons _ _ => rw [hdr] at hr; simp [extGlListListToList, LRel] at hr
        have := drop_eq_nil_le hd
        simp only [Array.length_toList] at this
        exact ⟨rfl, by simp [actList]; omega⟩
  | .cons c cs, mi, ma, rows, bs, i, p, hb, hlen, hw, hr, hp, h => by
    cases mi with
    | nil => simp [CompressWrapPure.shardPinsOk] at h
    | cons pi ps =>
    cases ma with
    | nil => simp [CompressWrapPure.shardPinsOk] at h
    | cons b arest =>
    cases bs with
    | nil => simp [natListToList, LRel] at hb
    | cons bb bs =>
    obtain ⟨hbb, hbs⟩ := hb
    have hlen' : (natListToList arest).length = (sysCircuitListToList cs).length := by
      simpa [natListToList, sysCircuitListToList] using hlen
    have hw' := drop_eq_cons 0 hw.symm
    obtain ⟨hwi, hwrest⟩ := hw'
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      simp only [CompressWrapPure.shardPinsOk, beq_self_eq_true, ↓reduceIte] at h
      have ih := shardPinsOk_mirror Wfull A cs ps arest rows bs (i + 1) p hbs hlen'
        hwrest.symm hr hp h
      simpa [actAll, actList] using ih
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      cases rows with
      | nil => simp [CompressWrapPure.shardPinsOk] at h
      | cons row rows =>
      simp only [CompressWrapPure.shardPinsOk, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
      split at h
      · cases h
      rename_i hwid
      have hwid' : extGlListLen row = CompressWrapPure.pinnedWidth c pi := by simpa using hwid
      cases hda : A.toList.drop p with
      | nil => rw [hda] at hr; simp [extGlListListToList, LRel] at hr
      | cons a rest =>
      rw [hda] at hr
      obtain ⟨hra, hrr⟩ := hr
      obtain ⟨hga, hdr⟩ := drop_eq_cons #[] hda
      have hpA : p < A.size := by
        have := congrArg List.length hda
        simp only [List.length_drop, Array.length_toList, List.length_cons] at this
        omega
      have ih := shardPinsOk_mirror Wfull A cs ps arest rows bs (i + 1) (p + 1) hbs hlen'
        hwrest.symm (by rw [hdr]; exact hrr) (by omega) h
      have hsize : (A.getD p #[]).size = Wfull.getD i 0 := by
        rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD,
          hga, ← extListRel_len hra, hwid', hwi]
      refine ⟨?_, ?_⟩
      · simp only [actAll, ↓reduceIte, hsize, beq_self_eq_true, Bool.true_and]
        exact ih.1
      · simp only [actList, ↓reduceIte, List.length_cons]
        omega

/-- The widths of the mirror's key are CertiFRI's `pinnedWidth` of the key's system. -/
theorem pinnedWidth_eq {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {ci : Nat} (hci : ci < k.circuits.size) :
    Cryptix.CertiFRI.Stark.pinnedWidth sys ci = (mirrorWidths m.circuits m.prepIndices).getD ci 0 := by
  obtain ⟨hsc, hsi⟩ := toPinnedSystem_fields hs
  have hsz := indices_size_of_check hchk
  rw [mirrorWidths_getD m.circuits m.prepIndices k.circuits.toList k.preprocessedIndices.toList
    hrel.2.1 hrel.2.2.2 (by simp [hsz]) ci (by simpa using hci)]
  unfold Cryptix.CertiFRI.Stark.pinnedWidth Cryptix.CertiFRI.Stark.pinnedFixedWidth
  rw [hsc, hsi, circuits_getD_map hci]
  simp [KeyCircuit.toCircuit, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem shardPinsOk_ok01 : ∀ (ms : SysCircuitList) (mi : OptIdxList) (ma : NatList) (rs : ExtGlListList),
    CompressWrapPure.shardPinsOk ms mi ma rs = 0 ∨ CompressWrapPure.shardPinsOk ms mi ma rs = 1
  | .nil, _, _, .nil => Or.inr (by simp [CompressWrapPure.shardPinsOk])
  | .nil, _, _, .cons _ _ => Or.inl (by simp [CompressWrapPure.shardPinsOk])
  | .cons _ _, .nil, _, _ => Or.inl (by simp [CompressWrapPure.shardPinsOk])
  | .cons _ _, .cons _ _, .nil, _ => Or.inl (by simp [CompressWrapPure.shardPinsOk])
  | .cons c cs, .cons p ps, .cons b bs, rs => by
    simp only [CompressWrapPure.shardPinsOk]
    split
    · exact shardPinsOk_ok01 cs ps bs rs
    · cases rs with
      | nil => exact Or.inl rfl
      | cons r rs' =>
        dsimp only
        split
        · exact Or.inl rfl
        · exact shardPinsOk_ok01 cs ps bs rs'

/-- **One shard's claimed values**: the mirror's `shardPinsOk` gives CertiFRI's. -/
theorem shardPinsOk_bridge {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {ma : NatList} {active : Array Bool} (hbits : LRel BitRel (natListToList ma) active.toList)
    (hlen : natListLen ma = sysCircuitListLen m.circuits)
    {rows : ExtGlListList} {pins : Array (Array GoldilocksExt3)} (hrows : ExtListListRel rows pins)
    (h : CompressWrapPure.shardPinsOk m.circuits m.prepIndices ma rows = 1) :
    Cryptix.CertiFRI.Stark.shardPinsOk sys active pins = true := by
  have hlen' : (natListToList ma).length = (sysCircuitListToList m.circuits).length := by
    rw [natListToList_length, sysCircuitListToList_length, hlen]
  obtain ⟨hall, hsize⟩ := shardPinsOk_mirror (mirrorWidths m.circuits m.prepIndices) pins
    m.circuits m.prepIndices ma rows active.toList 0 0 hbits hlen' (by simp)
    (by rw [List.drop_zero]; exact hrows) (Nat.zero_le _) h
  have hnc : active.size = k.circuits.size := by
    have h1 := hbits.length_eq
    have h2 := hrel.2.1.length_eq
    simp only [Array.length_toList] at h1 h2
    omega
  unfold Cryptix.CertiFRI.Stark.shardPinsOk
  rw [activeIndices_eq]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨by omega, ?_⟩
  have hz := zipIdx_all_eq_actAll (fun ci pos => (pins.getD pos #[]).size ==
    Cryptix.CertiFRI.Stark.pinnedWidth sys ci) active.toList 0 0
  have hfun : (fun (x : Nat × Nat) => match x with
      | (ci, pos) => (pins.getD pos #[]).size == Cryptix.CertiFRI.Stark.pinnedWidth sys ci) =
      (fun x => (pins.getD x.2 #[]).size == Cryptix.CertiFRI.Stark.pinnedWidth sys x.1) := by
    funext x; cases x; rfl
  rw [hfun, hz]
  rw [actAll_congr active.toList 0 0 (fun j p' hj => by
    rw [Nat.zero_add, pinnedWidth_eq hrel hchk hs (by simp at hj; omega)])]
  exact hall

/-- **The claimed values of a batch**: the mirror's `pinsOk` gives CertiFRI's `pinsOk`, for
headers whose bitmaps have one bit per circuit. -/
theorem pinsOk_bridge {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys) :
    ∀ (hs' : ShardHeaderList) (pinned : OpenedRound)
      (headers : List (Stark.ShardHeader Goldilocks Digest))
      (pa : List (Array (Array GoldilocksExt3))),
      LRel HeaderRel (shardHeaderListToList hs') headers →
      LRel ExtListListRel (openedRoundToList pinned) pa →
      (∀ h ∈ shardHeaderListToList hs', natListLen h.active = sysCircuitListLen m.circuits) →
      CompressWrapPure.pinsOk m.circuits m.prepIndices hs' pinned = 1 →
      pa.length = headers.length ∧
        (headers.zip pa).all (fun x => Cryptix.CertiFRI.Stark.shardPinsOk sys x.1.active x.2) = true
  | .nil, .nil, [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | .nil, .cons _ _, _, _, _, _, _, h => by simp [CompressWrapPure.pinsOk] at h
  | .nil, _, _ :: _, _, hh, _, _, _ => by simp [shardHeaderListToList, LRel] at hh
  | .nil, .nil, [], _ :: _, _, hp, _, _ => by simp [openedRoundToList, LRel] at hp
  | .cons _ _, .nil, _, _, _, _, _, h => by simp [CompressWrapPure.pinsOk] at h
  | .cons _ _, .cons _ _, [], _, hh, _, _, _ => by simp [shardHeaderListToList, LRel] at hh
  | .cons _ _, .cons _ _, _ :: _, [], _, hp, _, _ => by simp [openedRoundToList, LRel] at hp
  | .cons h hrest, .cons pins prest, ha :: harest, pa :: parest, hh, hp, hlens, hok => by
    obtain ⟨hha, hhr⟩ := hh
    obtain ⟨hpa, hpr⟩ := hp
    simp only [CompressWrapPure.pinsOk] at hok
    split at hok
    · cases hok
    rename_i hsh
    have hsh1 : CompressWrapPure.shardPinsOk m.circuits m.prepIndices h.active pins = 1 := by
      exact (shardPinsOk_ok01 _ _ _ _).resolve_left (by simpa using hsh)
    have hone := shardPinsOk_bridge hrel hchk hs hha.1
      (hlens h (by simp [shardHeaderListToList])) hpa hsh1
    have ih := pinsOk_bridge hrel hchk hs hrest prest harest parest hhr hpr
      (fun x hx => hlens x (by simp [shardHeaderListToList, hx])) hok
    refine ⟨by simp [ih.1], ?_⟩
    simp only [List.zip_cons_cons, List.all_cons, hone, Bool.true_and]
    exact ih.2

/-- **The claimed values of a batch, in CertiFRI's form** (`Stark.pinsOk`). -/
theorem pinsOk_bridge_preamble {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {hs' : ShardHeaderList} {pinned : OpenedRound} {pre : BatchPreamble Goldilocks Digest}
    {pa : Array (Array (Array GoldilocksExt3))}
    (hh : LRel HeaderRel (shardHeaderListToList hs') pre.headers.toList)
    (hp : RoundRel pinned pa)
    (hlens : ∀ h ∈ shardHeaderListToList hs', natListLen h.active = sysCircuitListLen m.circuits)
    (hok : CompressWrapPure.pinsOk m.circuits m.prepIndices hs' pinned = 1) :
    Cryptix.CertiFRI.Stark.pinsOk sys pre pa = true := by
  obtain ⟨hl, hall⟩ := pinsOk_bridge hrel hchk hs hs' pinned pre.headers.toList pa.toList hh hp
    hlens hok
  unfold Cryptix.CertiFRI.Stark.pinsOk
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨by simpa using hl, ?_⟩
  have hfun : (fun (x : Stark.ShardHeader Goldilocks Digest × Array (Array GoldilocksExt3)) =>
      match x with | (h, pins) => Cryptix.CertiFRI.Stark.shardPinsOk sys h.active pins) =
      (fun x => Cryptix.CertiFRI.Stark.shardPinsOk sys x.1.active x.2) := by
    funext x; cases x; rfl
  rw [hfun]
  exact hall

/-! ## The point `z₀` -/

theorem natListToList_insertHeightDesc : ∀ (hs : NatList) (lh : Nat),
    lh ∈ natListToList (insertHeightDesc hs lh) ∧
      ∀ x ∈ natListToList hs, x ∈ natListToList (insertHeightDesc hs lh)
  | .nil, lh => ⟨by simp [insertHeightDesc, natListToList], by simp [natListToList]⟩
  | .cons h rest, lh => by
    by_cases he : h = lh
    · subst he
      have e : insertHeightDesc (.cons h rest) h = .cons h rest := by simp [insertHeightDesc]
      rw [e]
      exact ⟨List.mem_cons_self .., fun x hx => hx⟩
    · by_cases hlt : h < lh
      · have e : insertHeightDesc (.cons h rest) lh = .cons lh (.cons h rest) := by
          simp [insertHeightDesc, he, hlt]
        rw [e]
        exact ⟨List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩
      · have e : insertHeightDesc (.cons h rest) lh = .cons h (insertHeightDesc rest lh) := by
          simp [insertHeightDesc, he, hlt]
        rw [e]
        have ih := natListToList_insertHeightDesc rest lh
        refine ⟨List.mem_cons_of_mem _ ih.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.2 x hx)

theorem mem_collectHeightsDesc : ∀ (lds acc : NatList) (lb : Nat),
    (∀ x ∈ natListToList acc, x ∈ natListToList (collectHeightsDesc lds lb acc)) ∧
      ∀ ld ∈ natListToList lds, ld + lb ∈ natListToList (collectHeightsDesc lds lb acc)
  | .nil, acc, lb => ⟨fun x hx => hx, by simp [natListToList]⟩
  | .cons ld rest, acc, lb => by
    have hins := natListToList_insertHeightDesc acc (ld + lb)
    have ih := mem_collectHeightsDesc rest (insertHeightDesc acc (ld + lb)) lb
    simp only [collectHeightsDesc, natListToList, List.mem_cons]
    refine ⟨fun x hx => ih.1 x (hins.2 x hx), fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact ih.1 _ hins.1
    · exact ih.2 x hx

theorem pinningHeightsOk_mem {z0 : ExtGl} {lb : Nat} : ∀ {hs : NatList},
    pinningHeightsOk z0 hs lb = 1 → ∀ k ∈ natListToList hs,
      extEq (extExpPow2 z0 k) extOne ≠ 1 ∧
        extEq (extExpPow2 (extScale z0 glCosetShiftInv) (k + lb)) extOne ≠ 1
  | .nil, _, _, hk => by simp [natListToList] at hk
  | .cons h rest, hok, k, hk => by
    unfold pinningHeightsOk at hok
    split at hok
    · cases hok
    rename_i h1
    split at hok
    · cases hok
    rename_i h2
    simp only [natListToList, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ⟨fun e => h1 (by simp [e]), fun e => h2 (by simp [e])⟩
    · exact pinningHeightsOk_mem hok k hk

theorem cast_glCosetShiftInv : ((glCosetShiftInv : Nat) : ZP) = (7 : ZP)⁻¹ := by
  have h : ((glCosetShiftInv * 7 : Nat) : ZP) = ((1 : Nat) : ZP) := by
    rw [cast_eq_iff]; decide
  rw [Nat.cast_mul, Nat.cast_one] at h
  exact eq_inv_of_mul_eq_one_left (by simpa using h)

theorem toZMod_cosetShift : Goldilocks.toZMod (TwoAdicOps.cosetShift (F := Goldilocks)) = (7 : ZP) := by
  show Goldilocks.toZMod (Goldilocks.ofUInt64 7) = _
  rw [Goldilocks.toZMod_ofUInt64, show (7 : UInt64).toNat = 7 from rfl, Nat.cast_ofNat]

theorem toModel_one_ext : GoldilocksExt3.toModel (1 : GoldilocksExt3) = 1 :=
  GoldilocksExt3.toModel_one

theorem toModel_zero_ext : GoldilocksExt3.toModel (0 : GoldilocksExt3) = 0 :=
  GoldilocksExt3.toModel_zero

/-- **The pinning point of a shard**: the mirror's `pinningPointOk` on the shard's log heights
gives CertiFRI's `pinningPointOk` for a proof whose log heights they are, one per active
circuit. -/
theorem pinningPointOk_bridge {IP CP : Type} {z0m : ExtGl} {z0 : GoldilocksExt3} (hz : ExtRel z0m z0)
    {ldsm : NatList} {lb : Nat} {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    (hlds : natListToList ldsm = proof.logDegrees.toList)
    (hcount : (activeIndices proof.active).length ≤ proof.logDegrees.size)
    (hok : CompressWrapPure.pinningPointOk z0m ldsm lb = 1) :
    Cryptix.CertiFRI.Stark.pinningPointOk lb proof z0 = true := by
  unfold CompressWrapPure.pinningPointOk at hok
  split at hok
  · cases hok
  rename_i hnz
  have hmem := (mem_collectHeightsDesc ldsm .nil 0).2
  have hzm := toF3_of_extRel hz
  unfold Cryptix.CertiFRI.Stark.pinningPointOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  refine ⟨?_, fun pos hpos => ?_⟩
  · cases hb : (z0 == 0)
    · rfl
    · exfalso
      have := (GoldilocksExt3.beq_iff_toModel z0 0).mp hb
      rw [toModel_zero_ext, ← hzm, toF3_eq_zero_iff] at this
      exact hnz (by simp [this])
  · have hpos' : pos < proof.logDegrees.size := lt_of_lt_of_le hpos hcount
    set k := proof.logDegrees.getD pos 0 with hk
    have hkmem : k ∈ natListToList ldsm := by
      rw [hlds, hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos', Option.getD_some]
      exact Array.getElem_mem_toList hpos'
    obtain ⟨h1, h2⟩ := pinningHeightsOk_mem hok k (by simpa using hmem k hkmem)
    refine ⟨?_, ?_⟩
    · cases hb : (fieldPowTwo z0 k == 1)
      · rfl
      · exfalso
        have := (GoldilocksExt3.beq_iff_toModel _ 1).mp hb
        rw [toModel_fieldPowTwo, toModel_one_ext, ← hzm, ← toF3_extExpPow2, ← toF3_extOne,
          toF3_eq_iff] at this
        exact h1 this
    · cases hb : (fieldPowTwo (z0 * ExtensionOps.embed (F := Goldilocks)
          (TwoAdicOps.cosetShift (F := Goldilocks))⁻¹) (k + lb) == 1)
      · rfl
      · exfalso
        have := (GoldilocksExt3.beq_iff_toModel _ 1).mp hb
        rw [toModel_fieldPowTwo, toModel_one_ext, GoldilocksExt3.toModel_mul, toModel_embed,
          Goldilocks.toZMod_inv, toZMod_cosetShift, ← hzm, ← cast_glCosetShiftInv,
          mul_comm, ← toF3_extScale, ← toF3_extExpPow2, ← toF3_extOne, toF3_eq_iff] at this
        exact h2 this

end WireBridge
