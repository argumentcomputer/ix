import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Compression.WireBridge.Lists

/-! # One authentication path per query of an accepted MMCS opening (`WireBridge.MmcsPath`)

`CompressWrapPure.mmcsVerifyMulti` checks the openings of several queries against one Merkle root
by walking the *frontier*: the nodes of a layer that lie above a queried leaf, from the leaves to
the root (`frontierLeaves`, `frontierSortFuel`, `frontierFold`). Each node carries the rows of one
query below it, and a parent injects the rows of the matrices of its height from the rows of its
left child (`injectMaybe`); two sibling nodes must agree on the rows of every height up to the
parent's (`assertSameClaims` of `selectRowsLe`).

CertiFRI's `Merkle.verifyOpening` checks each query on its own: the query's rows are injected
along the query's own path (`Merkle.climb`). This module restates acceptance of
`mmcsVerifyMulti` in that form, on the mirror's data (`mmcsVerifyMulti_paths`): if every query
opens rows of the same widths (`RowsShape ws`), then for every query there is a list of sibling
digests, one per level, along which the query's leaf digest climbs to the root, injecting the
query's own rows (`MPath`).

The widths matter. `selectRowsLe` drops empty rows, so the agreement of two siblings on
`selectRowsLe` determines their rows of each height only when both have empty rows at the same
positions (`selectRows_eq_of_selectRowsLe`). `CompressWrapSpec.MmcsPathValid` leaves the rows of a
parent free up to that agreement and so does not determine the rows injected along a path; the
walk itself always injects the rows of a query.

The frontier lemmas of `CompressWrapSpec` (merge, split, sort, one level, leaves) are private to
that module; `WireBridge.Frontier` restates them with the same proofs.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec

namespace Frontier

theorem bitsToNum_inj :
    ∀ {b1 b2 : BitList},
      ValidBits b1 → ValidBits b2 → bitListLen b1 = bitListLen b2 →
      bitsToNum b1 = bitsToNum b2 → b1 = b2
  | .nil, .nil, _, _, _, _ => rfl
  | .cons x xs, .nil, _, _, hlen, _ => by simp [bitListLen] at hlen
  | .nil, .cons y ys, _, _, hlen, _ => by simp [bitListLen] at hlen; omega
  | .cons x xs, .cons y ys, ⟨hx, hxs⟩, ⟨hy, hys⟩, hlen, hnum => by
    simp only [bitListLen] at hlen
    simp only [bitsToNum] at hnum
    have hxy : x = y := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
    subst hxy
    have hrest : bitsToNum xs = bitsToNum ys := by omega
    rw [bitsToNum_inj hxs hys (by omega) hrest]

theorem frontierStrictlySorted_tail {a : FrontierNode} {rest : FrontierList}
    (hs : FrontierStrictlySorted (.cons a rest)) : FrontierStrictlySorted rest := by
  cases rest with
  | nil => trivial
  | cons b r => exact hs.2

theorem frontierStrictlySorted_lt_of_mem {a x : FrontierNode} {rest : FrontierList}
    (hs : FrontierStrictlySorted (.cons a rest)) (hm : FrontierMem x rest) : a.idx < x.idx := by
  induction rest generalizing a with
  | nil => cases hm
  | cons b r ih =>
    rcases hm with rfl | hmr
    · exact hs.1
    · exact Nat.lt_trans hs.1 (ih hs.2 hmr)

theorem frontierStrictlySorted_cons_of_lt {a : FrontierNode} {rest : FrontierList}
    (hlt : ∀ x, FrontierMem x rest → a.idx < x.idx)
    (hs : FrontierStrictlySorted rest) : FrontierStrictlySorted (.cons a rest) := by
  cases rest with
  | nil => trivial
  | cons b r => exact ⟨hlt b (Or.inl rfl), hs⟩

theorem frontierMergeFuel_sound (levels : Nat) :
    ∀ (fuel : Nat) (xs ys : FrontierList),
      FrontierAllWF levels xs → FrontierAllWF levels ys →
      FrontierStrictlySorted xs → FrontierStrictlySorted ys →
      (frontierMergeFuel fuel xs ys).ok = 1 →
      let out := (frontierMergeFuel fuel xs ys).nodes
      FrontierAllWF levels out ∧
      FrontierStrictlySorted out ∧
      (∀ z, FrontierMem z out ↔ FrontierMem z xs ∨ FrontierMem z ys)
  | 0, _, _, _, _, _, _, hok => by simp [frontierMergeFuel] at hok
  | fuel + 1, .nil, ys, _, hwy, _, hsy, _ =>
    ⟨hwy, hsy, fun z => by simp [frontierMergeFuel, FrontierMem]⟩
  | fuel + 1, .cons x xr, .nil, hwx, _, hsx, _, _ =>
    ⟨hwx, hsx, fun z => by simp [frontierMergeFuel, FrontierMem]⟩
  | fuel + 1, .cons x xr, .cons y yr, ⟨hwx1, hwxr⟩, ⟨hwy1, hwyr⟩, hsx, hsy, hok => by
    unfold frontierMergeFuel at hok ⊢
    dsimp only at hok ⊢
    by_cases hlt : x.idx < y.idx
    · rw [ite_eq_left hlt] at hok ⊢
      have ih := frontierMergeFuel_sound levels fuel xr (.cons y yr)
        hwxr ⟨hwy1, hwyr⟩ (frontierStrictlySorted_tail hsx) hsy hok
      refine ⟨⟨hwx1, ih.1⟩, ?_, ?_⟩
      · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
        intro z hz
        rcases (ih.2.2 z).mp hz with hzx | hzy
        · exact frontierStrictlySorted_lt_of_mem hsx hzx
        · rcases hzy with rfl | hzyr
          · exact hlt
          · exact Nat.lt_trans hlt (frontierStrictlySorted_lt_of_mem hsy hzyr)
      · intro z
        simp only [FrontierMem, ih.2.2]
        tauto
    · rw [ite_eq_right hlt] at hok ⊢
      by_cases heq : x.idx = y.idx
      · rw [ite_eq_left (beq_iff_eq.mpr heq)] at hok ⊢
        dsimp only at hok ⊢
        by_cases hde : digestBytesEq x.digest y.digest = 1 ∧ assertSameClaims x.rows y.rows = 1
        · have hrok : (frontierMergeFuel fuel xr yr).ok = 1 := by
            by_cases hr : (frontierMergeFuel fuel xr yr).ok = 1
            · exact hr
            · have hrf : ((frontierMergeFuel fuel xr yr).ok == 1) = false := beq_false_of_ne hr
              simp [hrf] at hok
          have hxy : x = y := by
            have hdig := (digestBytesEq_eq_one_iff x.digest y.digest).mp hde.1
            have hrows := (assertSameClaims_eq_one_iff x.rows y.rows).mp hde.2
            have hbits : x.bits = y.bits := bitsToNum_inj hwx1.1 hwy1.1
              (hwx1.2.1.trans hwy1.2.1.symm) (by rw [← hwx1.2.2, ← hwy1.2.2, heq])
            cases x; cases y; simp only at heq hbits hrows hdig
            subst heq; subst hbits; subst hrows; subst hdig; rfl
          have ih := frontierMergeFuel_sound levels fuel xr yr
            hwxr hwyr (frontierStrictlySorted_tail hsx) (frontierStrictlySorted_tail hsy) hrok
          refine ⟨⟨hwx1, ih.1⟩, ?_, ?_⟩
          · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
            intro z hz
            rcases (ih.2.2 z).mp hz with hzx | hzy
            · exact frontierStrictlySorted_lt_of_mem hsx hzx
            · rw [heq]; exact frontierStrictlySorted_lt_of_mem hsy hzy
          · intro z
            simp only [FrontierMem, ih.2.2, hxy]
            tauto
        · have hfb : (digestBytesEq x.digest y.digest == 1 && assertSameClaims x.rows y.rows == 1) = false := by
            by_cases h1 : digestBytesEq x.digest y.digest = 1
            · have h2 : assertSameClaims x.rows y.rows ≠ 1 := fun h => hde ⟨h1, h⟩
              simp [h1, beq_false_of_ne h2]
            · simp [beq_false_of_ne h1]
          simp only [hfb, Bool.false_eq_true, ↓reduceIte, show ((0 : Nat) == 1) = false from rfl,
            Bool.false_and] at hok
          cases hok
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact heq)] at hok ⊢
        have hgt : y.idx < x.idx := by omega
        have ih := frontierMergeFuel_sound levels fuel (.cons x xr) yr
          ⟨hwx1, hwxr⟩ hwyr hsx (frontierStrictlySorted_tail hsy) hok
        refine ⟨⟨hwy1, ih.1⟩, ?_, ?_⟩
        · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
          intro z hz
          rcases (ih.2.2 z).mp hz with hzx | hzy
          · rcases hzx with rfl | hzxr
            · exact hgt
            · exact Nat.lt_trans hgt (frontierStrictlySorted_lt_of_mem hsx hzxr)
          · exact frontierStrictlySorted_lt_of_mem hsy hzy
        · intro z
          simp only [FrontierMem, ih.2.2]
          tauto

theorem frontierSplit_props (levels : Nat) :
    ∀ xs : FrontierList,
      FrontierAllWF levels xs →
      let p := frontierSplit xs
      FrontierAllWF levels p.left ∧
      FrontierAllWF levels p.right ∧
      frontierLen p.left + frontierLen p.right = frontierLen xs ∧
      (2 ≤ frontierLen xs → frontierLen p.left < frontierLen xs ∧ frontierLen p.right < frontierLen xs) ∧
      (∀ z, FrontierMem z xs ↔ FrontierMem z p.left ∨ FrontierMem z p.right)
  | .nil, _ => ⟨trivial, trivial, rfl, fun h => by simp [frontierLen] at h, fun _ => by simp [frontierSplit, FrontierMem]⟩
  | .cons x .nil, ⟨hwx, _⟩ =>
    ⟨⟨hwx, trivial⟩, trivial, rfl, fun h => by simp [frontierLen] at h,
     fun _ => by simp [frontierSplit, FrontierMem]⟩
  | .cons x (.cons y rest), ⟨hwx, hwy, hwr⟩ => by
    have ih := frontierSplit_props levels rest hwr
    unfold frontierSplit
    dsimp only
    refine ⟨⟨hwx, ih.1⟩, ⟨hwy, ih.2.1⟩,
      by simp only [frontierLen]; omega,
      fun _ => by simp only [frontierLen]; omega,
      fun z => by simp only [FrontierMem, ih.2.2.2.2]; tauto⟩

theorem frontierSortFuel_sound (levels : Nat) :
    ∀ (fuel : Nat) (xs : FrontierList),
      FrontierAllWF levels xs →
      frontierLen xs ≤ fuel →
      (frontierSortFuel fuel xs).ok = 1 →
      let out := (frontierSortFuel fuel xs).nodes
      FrontierAllWF levels out ∧
      FrontierStrictlySorted out ∧
      (∀ z, FrontierMem z out ↔ FrontierMem z xs)
  | 0, xs, hwf, hlen, _ => by
    cases xs with
    | nil => exact ⟨trivial, trivial, fun _ => Iff.rfl⟩
    | cons _ _ => simp [frontierLen] at hlen
  | fuel + 1, .nil, _, _, _ => ⟨trivial, trivial, fun _ => Iff.rfl⟩
  | fuel + 1, .cons x .nil, hwf, _, _ => ⟨hwf, trivial, fun _ => Iff.rfl⟩
  | fuel + 1, .cons x (.cons y rest), hwf, hlen, hok => by
    unfold frontierSortFuel at hok ⊢
    dsimp only at hok ⊢
    have hsp := frontierSplit_props levels (.cons x (.cons y rest)) hwf
    have hge2 : 2 ≤ frontierLen (.cons x (.cons y rest)) := by simp [frontierLen]; omega
    obtain ⟨hwL, hwR, _, hltSp, hmemSp⟩ := hsp
    obtain ⟨hlL, hlR⟩ := hltSp hge2
    generalize hpEq : frontierSplit (.cons x (.cons y rest)) = p at hwL hwR hlL hlR hmemSp hok ⊢
    generalize hslEq : frontierSortFuel fuel p.left = sl at hok ⊢
    generalize hsrEq : frontierSortFuel fuel p.right = sr at hok ⊢
    generalize hmEq : frontierMergeFuel (frontierLen sl.nodes + frontierLen sr.nodes + 1) sl.nodes sr.nodes = m at hok ⊢
    have hflags : sl.ok = 1 ∧ sr.ok = 1 ∧ m.ok = 1 := by
      by_cases h1 : sl.ok = 1
      · by_cases h2 : sr.ok = 1
        · by_cases h3 : m.ok = 1
          · exact ⟨h1, h2, h3⟩
          · have h3f : (m.ok == 1) = false := beq_false_of_ne h3; simp [h1, h2, h3f] at hok
        · have h2f : (sr.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
      · have h1f : (sl.ok == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
    have ihL := frontierSortFuel_sound levels fuel p.left hwL (by omega) (hslEq.symm ▸ hflags.1)
    have ihR := frontierSortFuel_sound levels fuel p.right hwR (by omega) (hsrEq.symm ▸ hflags.2.1)
    rw [hslEq] at ihL; rw [hsrEq] at ihR
    have ihM := frontierMergeFuel_sound levels (frontierLen sl.nodes + frontierLen sr.nodes + 1)
      sl.nodes sr.nodes ihL.1 ihR.1 ihL.2.1 ihR.2.1 (hmEq.symm ▸ hflags.2.2)
    rw [hmEq] at ihM
    refine ⟨ihM.1, ihM.2.1, fun z => ?_⟩
    rw [ihM.2.2, ihL.2.2, ihR.2.2, ← hmemSp]


theorem frontierLevelFuel_sound (lhs : NatList) (levels : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      FrontierAllWF (levels + 1) nodes →
      FrontierStrictlySorted nodes →
      (frontierLevelFuel fuel nodes proof lhs levels).ok = 1 →
      let out := (frontierLevelFuel fuel nodes proof lhs levels).nodes
      FrontierAllWF levels out ∧
      FrontierStrictlySorted out ∧
      (∀ p, FrontierMem p out → ∃ n, FrontierMem n nodes ∧ n.idx / 2 = p.idx) ∧
      (∀ n, FrontierMem n nodes → ∃ p, FrontierMem p out ∧ MmcsStep lhs levels n p)
  | 0, _, _, _, _, hok => by simp [frontierLevelFuel] at hok
  | fuel + 1, .nil, proof, _, _, _ =>
    ⟨trivial, trivial, (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | fuel + 1, .cons a rest, proof, ⟨hwa, hwr⟩, hsort, hok => by
    rcases haBits : a.bits with _ | ⟨abit, aParentBits⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haParentWF : ValidBits aParentBits ∧ bitListLen aParentBits = levels := by
      have h1 := hwa.1; have h2 := hwa.2.1
      rw [haBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
      exact ⟨h1.2, by omega⟩
    have haIdxDiv : a.idx / 2 = bitsToNum aParentBits := by
      have := hwa.2.2; rw [haBits] at this; simp only [bitsToNum] at this
      rcases hab01 with rfl | rfl <;> omega
    cases rest with
    | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuel at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        unfold frontierLevelFuel at hok ⊢
        dsimp only at hok ⊢
        rw [haBits] at hok ⊢
        dsimp only at hok ⊢
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, trivial⟩, trivial, ?_, ?_⟩
        · intro p hp
          rcases hp with rfl | hm
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · cases hm
        · intro n hn
          rcases hn with rfl | hm
          · exact ⟨_, Or.inl rfl, ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hok, rfl⟩⟩
          · cases hm
    | cons b brest =>
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bParentBits⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbParentWF : ValidBits bParentBits ∧ bitListLen bParentBits = levels := by
        have h1 := hwb.1; have h2 := hwb.2.1
        rw [hbBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
        exact ⟨h1.2, by omega⟩
      have hbIdxDiv : b.idx / 2 = bitsToNum bParentBits := by
        have := hwb.2.2; rw [hbBits] at this; simp only [bitsToNum] at this
        rcases hbb01 with rfl | rfl <;> omega
      unfold frontierLevelFuel at hok ⊢
      dsimp only at hok ⊢
      rw [haBits, hbBits] at hok ⊢
      dsimp only at hok ⊢
      by_cases hpar : bitsToNum aParentBits = bitsToNum bParentBits
      · rw [ite_eq_left (beq_iff_eq.mpr hpar)] at hok ⊢
        dsimp only at hok ⊢
        set sameOk := assertSameClaims (selectRowsLe a.rows lhs levels) (selectRowsLe b.rows lhs levels)
        set merged := injectMaybe a.rows lhs levels (v6MerkleCompress a.digest b.digest)
        generalize htailEq : frontierLevelFuel fuel brest proof lhs levels = tail at hok ⊢
        have hfl : sameOk = 1 ∧ merged.ok = 1 ∧ tail.ok = 1 := by
          by_cases h1 : sameOk = 1
          · by_cases h2 : merged.ok = 1
            · by_cases h3 : tail.ok = 1
              · exact ⟨h1, h2, h3⟩
              · have h3f : (tail.ok == 1) = false := beq_false_of_ne h3; simp [h1, h2, h3f] at hok
            · have h2f : (merged.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
          · have h1f : (sameOk == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
        have hsameRows : selectRowsLe a.rows lhs levels = selectRowsLe b.rows lhs levels :=
          (assertSameClaims_eq_one_iff _ _).mp hfl.1
        have hab0 : abit = 0 ∧ bbit = 1 := by
          have habLt : a.idx < b.idx := hsort.1
          have hae := hwa.2.2; have hbe := hwb.2.2
          rw [haBits] at hae; rw [hbBits] at hbe
          simp only [bitsToNum] at hae hbe
          rcases hab01 with rfl | rfl <;> rcases hbb01 with rfl | rfl <;> omega
        have hparBits : aParentBits = bParentBits :=
          bitsToNum_inj haParentWF.1 hbParentWF.1 (haParentWF.2.trans hbParentWF.2.symm) hpar
        have ih := frontierLevelFuel_sound lhs levels fuel brest proof hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort)) (htailEq.symm ▸ hfl.2.2)
        rw [htailEq] at ih
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
        · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
          intro p hp
          obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
          have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnm
          have hbe := hwb.2.2; rw [hbBits, hab0.2] at hbe; simp only [bitsToNum] at hbe
          dsimp only
          omega
        · intro p hp
          rcases hp with rfl | hpt
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
            exact ⟨n, Or.inr (Or.inr hnm), hndiv⟩
        · intro n hn
          rcases hn with rfl | rfl | hnbr
          · refine ⟨_, Or.inl rfl, ⟨abit, aParentBits, b.digest, haBits, hab01, rfl, rfl, rfl, ?_, ?_⟩⟩
            · simp only [compressOrdered, hab0.1, beq_self_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrdered, hab0.1, beq_self_eq_true, ↓reduceIte]; rfl
          · refine ⟨_, Or.inl rfl, ⟨bbit, bParentBits, a.digest, hbBits, hbb01, hpar, hparBits, hsameRows, ?_, ?_⟩⟩
            · simp only [compressOrdered, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrdered, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; rfl
          · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hnbr
            exact ⟨p, Or.inr hpm, hstep⟩
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hpar)] at hok ⊢
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          dsimp only at hok ⊢
          set merged := injectMaybe a.rows lhs levels (compressOrdered abit a.digest sib)
          generalize htailEq : frontierLevelFuel fuel (.cons b brest) prest lhs levels = tail at hok ⊢
          have hfl : merged.ok = 1 ∧ tail.ok = 1 := by
            by_cases h1 : merged.ok = 1
            · by_cases h2 : tail.ok = 1
              · exact ⟨h1, h2⟩
              · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
            · have h1f : (merged.ok == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
          have ih := frontierLevelFuel_sound lhs levels fuel (.cons b brest) prest ⟨hwb, hwbr⟩
            hsort.2 (htailEq.symm ▸ hfl.2)
          rw [htailEq] at ih
          refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
          · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
            intro p hp
            obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
            have hlt_ab : bitsToNum aParentBits < bitsToNum bParentBits := by
              have : a.idx < b.idx := hsort.1; omega
            dsimp only
            rcases hnm with rfl | hnbr
            · omega
            · have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnbr
              omega
          · intro p hp
            rcases hp with rfl | hpt
            · exact ⟨a, Or.inl rfl, haIdxDiv⟩
            · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
              exact ⟨n, Or.inr hnm, hndiv⟩
          · intro n hn
            rcases hn with rfl | hrest
            · exact ⟨_, Or.inl rfl, ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hfl.1, rfl⟩⟩
            · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hrest
              exact ⟨p, Or.inr hpm, hstep⟩


theorem frontierLeaves_sound (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3),
      ValidQueryIndices logMax indices →
      (frontierLeaves indices rows lhs logMax).ok = 1 →
      let out := (frontierLeaves indices rows lhs logMax).nodes
      FrontierAllWF logMax out ∧
      (∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAt qRows lhs logMax).ok = 1 ∧
        FrontierMem { idx := bitsToNum idxBits, bits := idxBits, rows := qRows,
                      digest := (leafHashAt qRows lhs logMax).digest } out)
  | .nil, .nil, _, _ => ⟨trivial, fun _ _ hm => by cases hm⟩
  | .nil, .cons _ _, _, hok => by simp [frontierLeaves] at hok
  | .cons _ _, .nil, _, hok => by simp [frontierLeaves] at hok
  | .cons bits irest, .cons r rrest, ⟨hvb, hlb, hvrest⟩, hok => by
    unfold frontierLeaves at hok ⊢
    dsimp only at hok ⊢
    set d := leafHashAt r lhs logMax
    generalize htEq : frontierLeaves irest rrest lhs logMax = tail at hok ⊢
    have hfl : d.ok = 1 ∧ tail.ok = 1 := by
      by_cases h1 : d.ok = 1
      · by_cases h2 : tail.ok = 1
        · exact ⟨h1, h2⟩
        · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
      · have h1f : (d.ok == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
    have ih := frontierLeaves_sound lhs logMax irest rrest hvrest (htEq.symm ▸ hfl.2)
    rw [htEq] at ih
    refine ⟨⟨⟨hvb, hlb, rfl⟩, ih.1⟩, ?_⟩
    intro idxBits qRows hm
    rcases hm with ⟨rfl, rfl⟩ | hmr
    · exact ⟨hfl.1, Or.inl rfl⟩
    · obtain ⟨hd, hmem⟩ := ih.2 idxBits qRows hmr
      exact ⟨hd, Or.inr hmem⟩

theorem frontierLeaves_ok_zero_or_one (lhs : NatList) (logMax : Nat) :
    ∀ indices rows, (frontierLeaves indices rows lhs logMax).ok = 0 ∨
      (frontierLeaves indices rows lhs logMax).ok = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons _ _, .cons _ _ => by unfold frontierLeaves; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem frontierSortFuel_ok_zero_or_one :
    ∀ fuel xs, (frontierSortFuel fuel xs).ok = 0 ∨ (frontierSortFuel fuel xs).ok = 1
  | 0, _ => Or.inr rfl
  | _ + 1, .nil => Or.inr rfl
  | _ + 1, .cons _ .nil => Or.inr rfl
  | _ + 1, .cons _ (.cons _ _) => by
    unfold frontierSortFuel; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem frontierFold_ok_zero_or_one (lhs : NatList) :
    ∀ levels nodes proof, (frontierFold nodes proof lhs levels).ok = 0 ∨
      (frontierFold nodes proof lhs levels).ok = 1
  | 0, _, _ => Or.inr rfl
  | levels + 1, nodes, proof => by
    unfold frontierFold; dsimp only; split
    · exact Or.inl rfl
    · exact frontierFold_ok_zero_or_one lhs levels _ _


theorem frontierLevelFuel_ok_zero_or_one (lhs : NatList) (levels : Nat) :
    ∀ f ns pr,
      (frontierLevelFuel f ns pr lhs levels).ok = 0 ∨
      (frontierLevelFuel f ns pr lhs levels).ok = 1 := by
    intro f; induction f with
    | zero => intro _ _; exact Or.inl rfl
    | succ f ih =>
      intro ns pr; unfold frontierLevelFuel
      cases ns with
      | nil => exact Or.inr rfl
      | cons a rest =>
        dsimp only
        cases ha : a.bits with
        | nil => exact Or.inl rfl
        | cons abit aPB =>
          dsimp only
          cases rest with
          | nil =>
            cases pr with
            | nil => exact Or.inl rfl
            | cons sib prest =>
              dsimp only
              unfold injectMaybe; split
              · exact Or.inr rfl
              · unfold leafHashAt v6MerkleLeafHashChecked; dsimp only
                cases selectRows a.rows lhs levels with
                | nil => exact Or.inr rfl
                | cons r rr =>
                  unfold flattenRowsChecked; dsimp only
                  by_cases hfc : ((flattenRowChecked r (flattenRowsChecked rr).bytes).ok == 1 &&
                      (flattenRowsChecked rr).ok == 1) = true
                  · rw [ite_eq_left hfc]; exact Or.inr rfl
                  · rw [ite_eq_right hfc]; exact Or.inl rfl
          | cons b brest =>
            dsimp only
            cases hb : b.bits with
            | nil => exact Or.inl rfl
            | cons _ bPB =>
              dsimp only
              by_cases hp : bitsToNum aPB = bitsToNum bPB
              · rw [ite_eq_left (beq_iff_eq.mpr hp)]; dsimp only
                by_cases hc : (assertSameClaims (selectRowsLe a.rows lhs levels)
                    (selectRowsLe b.rows lhs levels) == 1 &&
                    (injectMaybe a.rows lhs levels (v6MerkleCompress a.digest b.digest)).ok == 1 &&
                    (frontierLevelFuel f brest pr lhs levels).ok == 1) = true
                · rw [ite_eq_left hc]; exact Or.inr rfl
                · rw [ite_eq_right hc]; exact Or.inl rfl
              · rw [ite_eq_right (by rw [beq_iff_eq]; exact hp)]
                cases pr with
                | nil => exact Or.inl rfl
                | cons sib prest =>
                  dsimp only
                  by_cases hc : ((injectMaybe a.rows lhs levels (compressOrdered abit a.digest sib)).ok == 1 &&
                      (frontierLevelFuel f (.cons b brest) prest lhs levels).ok == 1) = true
                  · rw [ite_eq_left hc]; exact Or.inr rfl
                  · rw [ite_eq_right hc]; exact Or.inl rfl

theorem frontierAllWF_mem {levels : Nat} :
    ∀ {nodes : FrontierList}, FrontierAllWF levels nodes →
      ∀ n, FrontierMem n nodes → FrontierNodeWF levels n
  | .nil, _, _, hm => hm.elim
  | .cons _ _, ⟨hw, hr⟩, n, hm => by
    rcases hm with rfl | hm
    · exact hw
    · exact frontierAllWF_mem hr n hm

/-- Every parent the walk computes at one level carries the rows of a node below it. -/
theorem frontierLevelFuel_rows (lhs : NatList) (levels : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList) (p : FrontierNode),
      FrontierMem p (frontierLevelFuel fuel nodes proof lhs levels).nodes →
      ∃ n, FrontierMem n nodes ∧ p.rows = n.rows
  | 0, nodes, _, p, hp => ⟨p, by simpa [frontierLevelFuel] using hp, rfl⟩
  | fuel + 1, nodes, proof, p, hp => by
    unfold frontierLevelFuel at hp
    cases nodes with
    | nil => exact hp.elim
    | cons a rest =>
      dsimp only at hp
      cases ha : a.bits with
      | nil => rw [ha] at hp; exact hp.elim
      | cons abit aPB =>
        rw [ha] at hp
        dsimp only at hp
        cases rest with
        | nil =>
          cases proof with
          | nil => exact hp.elim
          | cons sib prest =>
            rcases hp with rfl | hp
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact hp.elim
        | cons b brest =>
          dsimp only at hp
          cases hb : b.bits with
          | nil => rw [hb] at hp; exact hp.elim
          | cons bbit bPB =>
            rw [hb] at hp
            dsimp only at hp
            split at hp
            · rcases hp with rfl | hp
              · exact ⟨a, Or.inl rfl, rfl⟩
              · obtain ⟨n, hn, hr⟩ := frontierLevelFuel_rows lhs levels fuel brest proof p hp
                exact ⟨n, Or.inr (Or.inr hn), hr⟩
            · cases proof with
              | nil => exact hp.elim
              | cons sib prest =>
                rcases hp with rfl | hp
                · exact ⟨a, Or.inl rfl, rfl⟩
                · obtain ⟨n, hn, hr⟩ :=
                    frontierLevelFuel_rows lhs levels fuel (.cons b brest) prest p hp
                  exact ⟨n, Or.inr hn, hr⟩

/-- Every leaf of the frontier carries the rows of a query. -/
theorem frontierLeaves_rows (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3) (n : FrontierNode),
      FrontierMem n (frontierLeaves indices rows lhs logMax).nodes →
      n.rows ∈ WireBridge.u64List3ToList rows
  | .nil, .nil, _, hn => hn.elim
  | .nil, .cons _ _, _, hn => hn.elim
  | .cons _ _, .nil, _, hn => hn.elim
  | .cons _ irest, .cons r rrest, n, hn => by
    unfold frontierLeaves at hn
    dsimp only at hn
    rcases hn with rfl | hn
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (frontierLeaves_rows lhs logMax irest rrest n hn)

/-- Two nodes of a strictly sorted frontier with one index are one node. -/
theorem frontierStrictlySorted_unique :
    ∀ {xs : FrontierList}, FrontierStrictlySorted xs →
      ∀ a b, FrontierMem a xs → FrontierMem b xs → a.idx = b.idx → a = b
  | .nil, _, _, _, ha, _, _ => ha.elim
  | .cons _ _, hss, a, b, ha, hb, hi => by
    rcases ha with rfl | hat <;> rcases hb with rfl | hbt
    · rfl
    · have := frontierStrictlySorted_lt_of_mem hss hbt; omega
    · have := frontierStrictlySorted_lt_of_mem hss hat; omega
    · exact frontierStrictlySorted_unique (frontierStrictlySorted_tail hss) a b hat hbt hi

end Frontier

open Frontier

/-! ## Rows of the same widths -/

/-- Rows of the widths `ws`: one row per width, each of its width. -/
def RowsShape : List Nat → U64ListList → Prop
  | [], .nil => True
  | w :: ws, .cons r rr => u64ListLen r = w ∧ RowsShape ws rr
  | _, _ => False

/-- Two lists of rows of the same widths that agree on the non-empty rows of heights at most `L`
agree on the rows of every height at most `L`. -/
theorem selectRows_eq_of_selectRowsLe {L : Nat} (ws : List Nat) :
    ∀ (r1 r2 : U64ListList) (lhs : NatList), RowsShape ws r1 → RowsShape ws r2 →
      selectRowsLe r1 lhs L = selectRowsLe r2 lhs L →
      ∀ h, h ≤ L → selectRows r1 lhs h = selectRows r2 lhs h := by
  induction ws with
  | nil =>
    intro r1 r2 lhs h1 h2 _ h _
    cases r1 <;> cases r2 <;> simp_all [RowsShape]
  | cons w ws ih =>
    intro r1 r2 lhs h1 h2 heq h hh
    cases r1 with
    | nil => exact h1.elim
    | cons x1 t1 =>
      cases r2 with
      | nil => exact h2.elim
      | cons x2 t2 =>
        obtain ⟨hx1, ht1⟩ := h1
        obtain ⟨hx2, ht2⟩ := h2
        cases lhs with
        | nil => simp [selectRows]
        | cons lh lr =>
          simp only [selectRowsLe] at heq
          simp only [selectRows]
          by_cases hL : L < lh
          · simp only [hL, ↓reduceIte] at heq
            have hne : (lh == h) = false := by simp only [beq_eq_false_iff_ne]; omega
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih t1 t2 lr ht1 ht2 heq h hh
          · simp only [hL, ↓reduceIte] at heq
            cases x1 with
            | nil =>
              cases x2 with
              | nil =>
                simp only at heq ⊢
                rw [ih t1 t2 lr ht1 ht2 heq h hh]
              | cons _ _ => simp [u64ListLen] at hx1 hx2; omega
            | cons y1 ys1 =>
              cases x2 with
              | nil => simp [u64ListLen] at hx1 hx2; omega
              | cons y2 ys2 =>
                simp only [U64ListList.cons.injEq] at heq
                rw [heq.1, ih t1 t2 lr ht1 ht2 heq.2 h hh]

/-- The injection at height `k` reads the rows of height `k` only. -/
theorem injectMaybe_congr {R R' : U64ListList} {lhs : NatList} {k : Nat} (d : DigestBytes)
    (h : selectRows R lhs k = selectRows R' lhs k) :
    injectMaybe R lhs k d = injectMaybe R' lhs k d := by
  unfold injectMaybe leafHashAt
  rw [h]

/-! ## Paths -/

/-- `MPath lhs rows L bits d path root`: from the node of digest `d` at the index whose `L` bits
(least significant first) are `bits`, the sibling digests `path` (lowest level first) lead to
`root`. The parent at level `k` is `injectMaybe rows lhs k (compressOrdered b d sib)` for the low
bit `b` of the node's index, and every injection hashes canonical words. -/
def MPath (lhs : NatList) (rows : U64ListList) :
    Nat → BitList → DigestBytes → List DigestBytes → DigestBytes → Prop
  | 0, .nil, d, [], root => d = root
  | L + 1, .cons b bits, d, sib :: path, root =>
    (b = 0 ∨ b = 1) ∧ (injectMaybe rows lhs L (compressOrdered b d sib)).ok = 1 ∧
      MPath lhs rows L bits (injectMaybe rows lhs L (compressOrdered b d sib)).digest path root
  | _, _, _, _, _ => False

theorem MPath_zero {lhs : NatList} {rows : U64ListList} {d root : DigestBytes} :
    MPath lhs rows 0 .nil d [] root ↔ d = root := by
  simp [MPath]

theorem MPath_succ {lhs : NatList} {rows : U64ListList} {L b : Nat} {bits : BitList}
    {d sib root : DigestBytes} {path : List DigestBytes} :
    MPath lhs rows (L + 1) (.cons b bits) d (sib :: path) root ↔
      (b = 0 ∨ b = 1) ∧ (injectMaybe rows lhs L (compressOrdered b d sib)).ok = 1 ∧
        MPath lhs rows L bits (injectMaybe rows lhs L (compressOrdered b d sib)).digest path root := by
  simp [MPath]

/-- A path has one sibling and one bit per level. -/
theorem MPath.length {lhs : NatList} {rows : U64ListList} :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      MPath lhs rows L bits d path root → path.length = L ∧ bitListLen bits = L ∧ ValidBits bits
  | 0, .nil, _, [], _, _ => ⟨rfl, rfl, trivial⟩
  | 0, .nil, _, _ :: _, _, h => by simp [MPath] at h
  | 0, .cons _ _, _, _, _, h => by cases ‹List DigestBytes› <;> simp [MPath] at h
  | L + 1, .nil, _, _, _, h => by cases ‹List DigestBytes› <;> simp [MPath] at h
  | L + 1, .cons _ _, _, [], _, h => by simp [MPath] at h
  | L + 1, .cons b bits, d, sib :: path, root, h => by
    obtain ⟨hb, -, hp⟩ := MPath_succ.mp h
    obtain ⟨h1, h2, h3⟩ := MPath.length L bits _ path root hp
    exact ⟨by simp [h1], by simp [bitListLen, h2]; omega, ⟨hb, h3⟩⟩

/-- A path depends on the rows of the heights below its length only. -/
theorem MPath.congr {lhs : NatList} {R R' : U64ListList} :
    ∀ (L : Nat) (bits : BitList) (d : DigestBytes) (path : List DigestBytes) (root : DigestBytes),
      (∀ h, h < L → selectRows R lhs h = selectRows R' lhs h) →
      MPath lhs R L bits d path root → MPath lhs R' L bits d path root
  | 0, .nil, _, [], _, _, hp => hp
  | 0, .nil, _, _ :: _, _, _, hp => by simp [MPath] at hp
  | 0, .cons _ _, _, _, _, _, hp => by cases ‹List DigestBytes› <;> simp [MPath] at hp
  | L + 1, .nil, _, _, _, _, hp => by cases ‹List DigestBytes› <;> simp [MPath] at hp
  | L + 1, .cons _ _, _, [], _, _, hp => by simp [MPath] at hp
  | L + 1, .cons b bits, d, sib :: path, root, hag, hp => by
    obtain ⟨hb, hok, hp⟩ := MPath_succ.mp hp
    have he := injectMaybe_congr (compressOrdered b d sib) (hag L (Nat.lt_succ_self L))
    refine MPath_succ.mpr ⟨hb, he ▸ hok, ?_⟩
    rw [← he]
    exact MPath.congr L bits _ path root (fun h hh => hag h (by omega)) hp

/-! ## The walk -/

/-- Every node of a frontier has rows of the widths `ws`. -/
def AllShape (ws : List Nat) (nodes : FrontierList) : Prop :=
  ∀ n, FrontierMem n nodes → RowsShape ws n.rows

/-- **The walk gives one path per node**: if the walk from a frontier of `levels`-bit nodes to the
root accepts, every node of the frontier has a path, injecting its own rows, to a node the walk
ends with. -/
theorem frontierFold_paths (lhs : NatList) (ws : List Nat) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      FrontierAllWF levels nodes → FrontierStrictlySorted nodes → AllShape ws nodes →
      (frontierFold nodes proof lhs levels).ok = 1 →
      ∀ n, FrontierMem n nodes → ∃ f path,
        FrontierMem f (frontierFold nodes proof lhs levels).nodes ∧
        MPath lhs n.rows levels n.bits n.digest path f.digest
  | 0, nodes, proof, hwf, _, _, _, n, hm => by
    refine ⟨n, [], by simpa [frontierFold] using hm, ?_⟩
    have hw := frontierAllWF_mem hwf n hm
    have hb : n.bits = .nil := by
      have h2 := hw.2.1
      cases hnb : n.bits with
      | nil => rfl
      | cons _ _ => rw [hnb] at h2; simp [bitListLen] at h2
    rw [hb]
    exact MPath_zero.mpr rfl
  | levels + 1, nodes, proof, hwf, hsort, hsh, hok, n, hm => by
    unfold frontierFold at hok ⊢
    dsimp only at hok ⊢
    have hst01 := frontierLevelFuel_ok_zero_or_one lhs levels (frontierLen nodes + 1) nodes proof
    have hlevRows := frontierLevelFuel_rows lhs levels (frontierLen nodes + 1) nodes proof
    generalize hstEq : frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs levels = st
      at hok hst01 hlevRows ⊢
    rcases hst01 with hst0 | hst1
    · simp [hst0] at hok
    · have hstf : (st.ok == 0) = false := by rw [hst1]; rfl
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hlev := frontierLevelFuel_sound lhs levels (frontierLen nodes + 1) nodes proof hwf hsort
        (hstEq.symm ▸ hst1)
      rw [hstEq] at hlev
      have hshSt : AllShape ws st.nodes := by
        intro p hp
        obtain ⟨n', hn', hr⟩ := hlevRows p hp
        rw [hr]
        exact hsh n' hn'
      obtain ⟨p, hpm, b, restBits, sib, hnb, hb01, -, hpb, hsel, hinj, hpd⟩ := hlev.2.2.2 n hm
      obtain ⟨f, path, hf, hpath⟩ :=
        frontierFold_paths lhs ws levels st.nodes st.proof hlev.1 hlev.2.1 hshSt hok p hpm
      have hagree := selectRows_eq_of_selectRowsLe ws p.rows n.rows lhs (hshSt p hpm) (hsh n hm) hsel
      refine ⟨f, sib :: path, hf, ?_⟩
      rw [hnb]
      have he := injectMaybe_congr (compressOrdered b n.digest sib) (hagree levels (Nat.le_refl _))
      refine MPath_succ.mpr ⟨hb01, he ▸ hinj, ?_⟩
      rw [← he, ← hpd, ← hpb]
      exact MPath.congr levels _ _ path _ (fun h hh => hagree h (by omega)) hpath

/-! ## Accepted multi-openings -/

/-- **One path per query of an accepted MMCS opening**: if `mmcsVerifyMulti` accepts on valid
`logMax`-bit query indices and every query opens rows of the widths `ws`, the cap is one root, and
for every query the leaf digest of its rows of height `logMax` climbs to the root along some path,
injecting the query's own rows at every level; every word hashed on the way is canonical. -/
theorem mmcsVerifyMulti_paths {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat} (ws : List Nat)
    (hvIdx : ValidQueryIndices logMax indices)
    (hshape : ∀ q ∈ u64List3ToList rows, RowsShape ws q)
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    ∃ root : DigestBytes, cap = .cons root .nil ∧
      ∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAt qRows lhs logMax).ok = 1 ∧
        ∃ path, MPath lhs qRows logMax idxBits (leafHashAt qRows lhs logMax).digest path root := by
  unfold mmcsVerifyMulti at hok
  by_cases hlen : u64List3Len rows ≠ bitListListLen indices
  · rw [ite_eq_left (bne_iff_ne.mpr hlen)] at hok; cases hok
  · rw [ite_eq_right (by rw [bne_iff_ne]; exact hlen)] at hok
    dsimp only at hok
    have hl01 := frontierLeaves_ok_zero_or_one lhs logMax indices rows
    have hlRows := frontierLeaves_rows lhs logMax indices rows
    have hleaves0 := frontierLeaves_sound lhs logMax indices rows hvIdx
    generalize hlEq : frontierLeaves indices rows lhs logMax = leavesRes
      at hok hl01 hlRows hleaves0
    rcases hl01 with hl0 | hl1
    · simp [hl0] at hok
    · rw [ite_eq_right (by rw [beq_iff_eq, hl1]; omega)] at hok
      have hs01 := frontierSortFuel_ok_zero_or_one (frontierLen leavesRes.nodes + 2) leavesRes.nodes
      have hleaves := hleaves0 hl1
      have hsorted0 := frontierSortFuel_sound logMax (frontierLen leavesRes.nodes + 2)
        leavesRes.nodes hleaves.1 (by omega)
      generalize hsEq : frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes = sortedRes
        at hok hs01 hsorted0
      rcases hs01 with hs0 | hs1
      · simp [hs0] at hok
      · rw [ite_eq_right (by rw [beq_iff_eq, hs1]; omega)] at hok
        have hsorted := hsorted0 hs1
        have hf01 := frontierFold_ok_zero_or_one lhs logMax sortedRes.nodes proof
        have hshS : AllShape ws sortedRes.nodes := fun n hn =>
          hshape _ (hlRows n ((hsorted.2.2 n).mp hn))
        have hpaths := frontierFold_paths lhs ws logMax sortedRes.nodes proof hsorted.1 hsorted.2.1 hshS
        generalize hfEq : frontierFold sortedRes.nodes proof lhs logMax = foldRes at hok hf01 hpaths
        rcases hf01 with hf0 | hf1
        · simp [hf0] at hok
        · rw [ite_eq_right (by rw [beq_iff_eq, hf1]; omega)] at hok
          cases hpr : foldRes.proof with
          | cons _ _ => rw [hpr] at hok; cases hok
          | nil =>
            rw [hpr] at hok
            cases hfn : foldRes.nodes with
            | nil => rw [hfn] at hok; cases hok
            | cons root noMore =>
              rw [hfn] at hok
              cases noMore with
              | cons _ _ => cases hok
              | nil =>
                dsimp only at hok
                by_cases hidx : root.idx ≠ 0
                · rw [ite_eq_left (bne_iff_ne.mpr hidx)] at hok; cases hok
                · rw [ite_eq_right (by rw [bne_iff_ne]; exact hidx)] at hok
                  cases cap with
                  | nil => cases hok
                  | cons expected capRest =>
                    cases capRest with
                    | cons _ _ => cases hok
                    | nil =>
                      have hexp : expected = root.digest :=
                        (digestBytesEq_eq_one_iff expected root.digest).mp hok
                      refine ⟨expected, rfl, ?_⟩
                      intro idxBits qRows hm
                      obtain ⟨hlok, hmem⟩ := hleaves.2 idxBits qRows hm
                      obtain ⟨f, path, hf, hp⟩ := hpaths hf1 _ ((hsorted.2.2 _).mpr hmem)
                      rw [hfn] at hf
                      rcases hf with rfl | hf
                      · rw [hexp]
                        exact ⟨hlok, path, hp⟩
                      · exact hf.elim

end WireBridge
