import IxCCAiur.Compression.WireBridge.BucketSemantics
import IxCCAiur.Compression.WireBridge.QueryPoint

/-! # The finalized buckets of one query, in the field model (`WireBridge.RollBuckets`)

`finalizeBuckets` walks the buckets tallest first. Starting from the bits of the query index
`idx` over a first domain of `2 ^ n` points, the bucket of height `h` is evaluated at CertiFRI's
coset point of level `n - h` (`queryPt`), and its finalized reduced opening is
`Σ_s ro_s / (P_s - x)` over the three point slots, `P_s` the point of slot `s` at that height
(`slotPt`: `ζ`, `ζ·g_{h - logBlowup}`, `z₀`), each difference nonzero (`finalizeBuckets_spec`,
under pinning). Every finalized reduced opening is canonical (`finalizeBuckets_canon`).

`finalizeBuckets_items` combines this with `BucketsOk`: the finalized reduced opening of the
bucket of height `h` is `Σ_n W n · v_n / (P_{s_n} - x)` over the openings `(s_n, v_n)` at `h`,
in order (`regroup_by_slot`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-- The point of slot `s` at log-height `h`: `ζ`, `ζ` times the generator of order
`2 ^ (h - logBlowup)`, `z₀`. -/
def slotPt (zeta z0 : ExtGl) (lb h s : Nat) : Fp3Model :=
  if s = 0 then toF3 zeta
  else if s = 1 then Fp3Model.embed ((glTwoAdicGen (h - lb) : Nat) : ZP) * toF3 zeta
  else toF3 z0

/-- CertiFRI's query point at log-height `h` of a first domain of `2 ^ n` points. -/
def queryPt (n idx h : Nat) : Fp3Model :=
  Fp3Model.embed (Goldilocks.toZMod (TwoAdicOps.cosetShift (F := Goldilocks) *
    domainPoint (F := Goldilocks) n (n - h) (idx >>> (n - h))))

/-- The accumulator of slot `s` of a bucket. -/
def roSlot (b : Bucket) (s : Nat) : ExtGl :=
  if s = 0 then b.ro0 else if s = 1 then b.ro1 else b.ro2

/-- A finalized bucket against its bucket: same height, canonical, no slot point is the query
point, and the reduced opening is `Σ_s ro_s / (P_s - x)`. -/
def FinRel (zeta z0 : ExtGl) (lb n idx : Nat) (b : Bucket) (rb : RollBucket) : Prop :=
  rb.height = b.height ∧ ExtCanon rb.ro ∧
    (∀ s, s < 3 → slotPt zeta z0 lb b.height s - queryPt n idx b.height ≠ 0) ∧
    toF3 rb.ro = ∑ s ∈ Finset.range 3,
      toF3 (roSlot b s) * (slotPt zeta z0 lb b.height s - queryPt n idx b.height)⁻¹

/-- **Every finalized reduced opening is canonical.** -/
theorem finalizeBuckets_canon (lb : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) :
    ∀ (bs : BucketList) (infos : HeightInfoList) (curBits : BitList) (prevH : Nat),
      ∀ rb ∈ rollBucketListToList
        (finalizeBuckets bs infos curBits prevH lb zeta pinning z0).rollBuckets, ExtCanon rb.ro
  | .nil, .nil, _, _ => by simp [finalizeBuckets, rollBucketListToList]
  | .nil, .cons _ _, _, _ => by simp [finalizeBuckets, rollBucketListToList]
  | .cons _ _, .nil, _, _ => by simp [finalizeBuckets, rollBucketListToList]
  | .cons b brest, .cons info irest, curBits, prevH => by
    intro rb hrb
    unfold finalizeBuckets at hrb
    dsimp only at hrb
    split at hrb
    · simp [rollBucketListToList] at hrb
    · simp only [rollBucketListToList, List.mem_cons] at hrb
      rcases hrb with rfl | hrb
      · dsimp only
        split <;> exact extAdd_canon _ _
      · exact finalizeBuckets_canon lb zeta pinning z0 brest irest _ _ rb hrb

theorem bitListDrop_shift {n prevH h idx : Nat} (hh : h ≤ prevH) (hp : prevH ≤ n) :
    bitListDrop (prevH - h) (bitsOfNat prevH (idx >>> (n - prevH))) =
      bitsOfNat h (idx >>> (n - h)) := by
  rw [bitListDrop_bitsOfNat _ _ _ (Nat.sub_le _ _), ← Nat.shiftRight_add,
    show prevH - (prevH - h) = h by omega, show n - prevH + (prevH - h) = n - h by omega]

theorem sum_range_three (f : Nat → Fp3Model) :
    ∑ s ∈ Finset.range 3, f s = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

/-- **The finalized buckets, in the field model**, under pinning: bucket by bucket, `FinRel`. -/
theorem finalizeBuckets_spec (zeta z0 : ExtGl) (lb n idx : Nat) (hn : n ≤ 32) :
    ∀ (hs : NatList) (bs : BucketList) (prevH : Nat),
      bucketHeights bs = natListToList hs →
      (natListToList hs).Pairwise (· > ·) →
      (∀ h ∈ natListToList hs, h ≤ prevH) → prevH ≤ n →
      (finalizeBuckets bs (buildHeightInfos hs lb zeta) (bitsOfNat prevH (idx >>> (n - prevH)))
        prevH lb zeta 1 z0).ok ≠ 0 →
      LRel (FinRel zeta z0 lb n idx) (bucketsToList bs)
        (rollBucketListToList (finalizeBuckets bs (buildHeightInfos hs lb zeta)
          (bitsOfNat prevH (idx >>> (n - prevH))) prevH lb zeta 1 z0).rollBuckets)
  | .nil, .nil, _, _, _, _, _, _ => by
    simp [finalizeBuckets, buildHeightInfos, rollBucketListToList, bucketsToList,
      LRel]
  | .nil, .cons _ _, _, hh, _, _, _, _ => by
    simp [bucketHeights, bucketsToList, natListToList] at hh
  | .cons _ _, .nil, _, hh, _, _, _, _ => by
    simp [bucketHeights, bucketsToList, natListToList] at hh
  | .cons h rest, .cons b brest, prevH, hh, hsort, hle, hpn, hok => by
    simp only [bucketHeights, bucketsToList, natListToList, List.map_cons, List.cons.injEq] at hh
    obtain ⟨hbh, hrest⟩ := hh
    simp only [natListToList, List.pairwise_cons] at hsort
    have hhp : h ≤ prevH := hle h (by simp [natListToList])
    have hhn : h ≤ n := le_trans hhp hpn
    have hinfo : buildHeightInfos (.cons h rest) lb zeta =
        .cons (HeightInfo.mk h (extScale zeta (glTwoAdicGen (h - lb))) (glTwoAdicGen h))
          (buildHeightInfos rest lb zeta) := rfl
    rw [hinfo] at hok ⊢
    obtain ⟨rb, hrb, htail, hrbh, hd0, hd1, hd2, hro⟩ := finalizeBuckets_cons_spec b brest _ _ _
      prevH lb zeta 1 z0 hok
    have hcanon := finalizeBuckets_canon lb zeta 1 z0 (.cons b brest)
      (.cons (HeightInfo.mk h (extScale zeta (glTwoAdicGen (h - lb))) (glTwoAdicGen h))
        (buildHeightInfos rest lb zeta))
      (bitsOfNat prevH (idx >>> (n - prevH))) prevH
    rw [hrb] at hcanon ⊢
    dsimp only at hd0 hd1 hd2 hro htail
    rw [hbh, bitListDrop_shift hhp hpn] at hd0 hd1 hd2 hro htail
    have hx : ((glMul glCosetShift (glExpByBits (glTwoAdicGen h)
        (bitListRevOnto (bitsOfNat h (idx >>> (n - h))) .nil)) : Nat) : ZP) =
        Goldilocks.toZMod (TwoAdicOps.cosetShift (F := Goldilocks) *
          domainPoint (F := Goldilocks) n (n - h) (idx >>> (n - h))) :=
      cast_queryPoint n h idx hhn hn
    rw [hx] at hd0 hd1 hd2 hro
    rw [toF3_extScale] at hd1 hro
    simp only [rollBucketListToList]
    refine ⟨⟨hrbh, hcanon rb (by simp [rollBucketListToList]), ?_, ?_⟩, ?_⟩
    · intro s hs
      rw [hbh]
      unfold slotPt queryPt
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · exact hd0
      · exact hd1
      · exact hd2 rfl
    · rw [hro, hbh, sum_range_three]
      simp only [slotPt, queryPt, roSlot, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      ring
    · rw [hbh, bitListDrop_shift hhp hpn]
      exact finalizeBuckets_spec zeta z0 lb n idx hn rest brest h hrest hsort.2
        (fun h' hh' => Nat.le_of_lt (hsort.1 h' hh')) hhn htail

theorem slot_lt_of_mem_itemsAt {items : List OpenItem} {h : Nat}
    (hslot : ∀ i ∈ items, i.2.1 < 3) : ∀ o ∈ itemsAt h items, o.1 < 3 := by
  intro o ho
  unfold itemsAt at ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
  exact hslot i (List.mem_filter.mp hi).1

/-- **A finalized bucket from its openings**: the reduced opening of the bucket of height `h` is
`Σ_k W k · v_k / (P_{s_k} - x)` over the openings `(s_k, v_k)` at `h`, in order. -/
theorem finRel_items {zeta z0 : ExtGl} {lb n idx : Nat} {Wl : List Fp3Model}
    {items : List OpenItem} {b : Bucket} {rb : RollBucket}
    (hb : BucketOkL Wl (itemsAt b.height items) b) (hf : FinRel zeta z0 lb n idx b rb)
    (hslot : ∀ i ∈ items, i.2.1 < 3) :
    toF3 rb.ro = (((itemsAt b.height items).zipIdx 0).map fun (o, k) =>
      Wl.getD k 0 * o.2 * (slotPt zeta z0 lb b.height o.1 - queryPt n idx b.height)⁻¹).sum := by
  rw [hf.2.2.2, regroup_by_slot (fun k => Wl.getD k 0) (fun s => slotPt zeta z0 lb b.height s)
    (queryPt n idx b.height) 3 _ 0 (slot_lt_of_mem_itemsAt hslot)]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨-, h0, h1, h2⟩ := hb
  have hs3 : s < 3 := Finset.mem_range.mp hs
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · simp only [roSlot, ↓reduceIte, h0]
  · simp only [roSlot, one_ne_zero, ↓reduceIte, h1]
  · simp only [roSlot, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, h2]

end WireBridge
