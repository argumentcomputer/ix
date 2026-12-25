import IxCCAiur.Compression.WireBridge.PcsQueriesMulti
import IxCCAiur.Compression.WireBridge.PinnedRos

/-! # Multi-arity `MirrorRosAgreeMulti` from the openings (`WireBridge.RosAgreeMulti`)

This module generalizes `WireBridge.RosAgree` and `WireBridge.PinnedRos` from the binary schedule
`List.replicate R 1` (level `r`) to an arbitrary folding schedule `arities : List Nat` (level
`cumLogArity arities r`) and arbitrary `logFinalPolyLen`. `WireBridge.RollBuckets`
(`finalizeBuckets_spec`, `finRel_items`, `FinRel`, `slotPt`, `queryPt`) already handles arbitrary
strictly decreasing bucket height lists and is reused directly.

* `rollRel_of_heightsMulti` proves `RollRel logCur arities rbl` for strictly decreasing roll-in
  buckets whose heights land on round boundaries `logCur - cumLogArity arities (k + 1)` of a
  positive schedule `arities` with `arities.sum ≤ logCur`.
* `verifyQueryMulti_buckets_hit` extracts `sum ≤ logCur`, positive bounded log-arities, and that
  every roll-in bucket in `roRest` lands on a round boundary directly from an accepted
  `verifyQueryMulti` call (which requires `roRest = .nil` on exit).
* `toModel_queryRosMulti`, `size_queryRosMulti`, and `rosAgreeMulti_core` relate one query's
  finalized buckets to `queryRosMulti` along `arities` under `ItemsAgree`.
* `mirrorRosAgreeMulti_of_items` derives `MirrorRosAgreeMulti` from an accepted mirror PCS check
  under pinning and `PcsItemsAgree`, without assuming `logFinalPolyLen = 0` or binary folding.
* `pcsItemsAgree_of_pinnedWith`, `mirrorRosAgreeMulti_of_pinnedWith`,
  `mirrorRosAgreeMulti_of_pinned`, and `pcsQueriesAgreeMultiW_of_pinned` instantiate this at
  CertiFRI's pinned opening claims `openingClaimsPinned`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Cryptix.CertiFRI.Exec.Stark

/-! ## Multi-arity `RollRel` from heights -/

/-- **`RollRel` from heights along `arities`.** Roll-in buckets of strictly decreasing heights,
each landing on a folded round boundary `logCur - cumLogArity arities (k + 1)` (`k < arities.length`)
and carrying `g rb.height`, match the values of `g` at those boundaries when `arities` has
positive entries summing to at most `logCur` and `g` vanishes on heights in
`[logCur - arities.sum, logCur)` without a bucket. -/
theorem rollRel_of_heightsMulti (g : Nat → GoldilocksExt3) :
    ∀ (arities : List Nat) (logCur : Nat) (rbl : RollBucketList),
      arities.sum ≤ logCur →
      (∀ a ∈ arities, 0 < a) →
      (rollBucketListToList rbl).Pairwise (fun a b => a.height > b.height) →
      (∀ rb ∈ rollBucketListToList rbl,
        ∃ k < arities.length, rb.height = logCur - cumLogArity arities (k + 1)) →
      (∀ rb ∈ rollBucketListToList rbl, rb.ro = extGlOf (g rb.height)) →
      (∀ h, logCur - arities.sum ≤ h → h < logCur →
        (∀ rb ∈ rollBucketListToList rbl, rb.height ≠ h) → g h = 0) →
      RollRel logCur arities rbl
        ((List.range arities.length).map fun k => g (logCur - cumLogArity arities (k + 1)))
  | [], _, .nil, _, _, _, _, _, _ => rfl
  | [], _, .cons b _, _, _, _, hbound, _, _ => by
    obtain ⟨k, hk, -⟩ := hbound b (by simp [rollBucketListToList])
    exact absurd hk (Nat.not_lt_zero _)
  | a :: as, logCur, rbl, hsum, hpos, hp, hbound, hro, hz => by
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp] at hsum hpos hz
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hc1 : cumLogArity (a :: as) 1 = a := by simp [cumLogArity]
    have hfun : ((fun k => g (logCur - cumLogArity (a :: as) (k + 1))) ∘ Nat.succ) =
        fun k => g (logCur - a - cumLogArity as (k + 1)) := by
      funext k
      simp only [Function.comp_apply, Nat.succ_eq_add_one, cumLogArity_cons_succ, Nat.sub_sub]
    rw [hc1, hfun]
    cases rbl with
    | nil =>
      refine ⟨hz (logCur - a) (by omega) (by omega) (by simp [rollBucketListToList]), ?_⟩
      exact rollRel_of_heightsMulti g as (logCur - a) .nil (by omega) hpos.2 List.Pairwise.nil
        (by simp [rollBucketListToList]) (by simp [rollBucketListToList])
        (fun h h1 h2 _ => hz h (by omega) (by omega) (by simp [rollBucketListToList]))
    | cons b rest =>
      simp only [rollBucketListToList, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        at hp hbound hro
      by_cases hb : b.height = logCur - a
      · refine Or.inl ⟨hb, by rw [hro.1, hb], ?_⟩
        refine rollRel_of_heightsMulti g as (logCur - a) rest (by omega) hpos.2 hp.2
          (fun rb hrb => ?_) hro.2 (fun h h1 h2 hne => hz h (by omega) (by omega) ?_)
        · obtain ⟨k, hk, hkeq⟩ := hbound.2 rb hrb
          cases k with
          | zero =>
            rw [Nat.zero_add, hc1] at hkeq
            have := hp.1 rb hrb
            omega
          | succ k =>
            rw [cumLogArity_cons_succ, ← Nat.sub_sub] at hkeq
            exact ⟨k, by simp at hk; omega, hkeq⟩
        · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
          exact ⟨by omega, hne⟩
      · have hallne : ∀ rb ∈ rollBucketListToList (.cons b rest), rb.height ≠ logCur - a := by
          simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
          refine ⟨hb, fun rb hrb => ?_⟩
          obtain ⟨k, -, hkeq⟩ := hbound.1
          cases k with
          | zero =>
            rw [Nat.zero_add, hc1] at hkeq
            exact absurd hkeq hb
          | succ k =>
            rw [cumLogArity_cons_succ] at hkeq
            have := hp.1 rb hrb
            omega
        refine Or.inr ⟨hb, hz (logCur - a) (by omega) (by omega) hallne, ?_⟩
        refine rollRel_of_heightsMulti g as (logCur - a) (.cons b rest) (by omega) hpos.2
          (by simp only [rollBucketListToList, List.pairwise_cons]; exact hp) ?_ ?_ ?_
        · intro rb hrb
          have hrb' : rb = b ∨ rb ∈ rollBucketListToList rest := by
            simpa [rollBucketListToList] using hrb
          obtain ⟨k, hk, hkeq⟩ := hrb'.elim (fun h => h ▸ hbound.1) (hbound.2 rb)
          cases k with
          | zero =>
            rw [Nat.zero_add, hc1] at hkeq
            exact absurd hkeq (hallne rb hrb)
          | succ k =>
            rw [cumLogArity_cons_succ, ← Nat.sub_sub] at hkeq
            exact ⟨k, by simp at hk; omega, hkeq⟩
        · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
          exact hro
        · intro h h1 h2 hne
          exact hz h (by omega) (by omega) hne

/-! ## Accepted `verifyQueryMulti` consumes every roll-in bucket on a round boundary -/

private theorem rollinArity_buckets_hit {folded : ExtGl} {logCur la : Nat} {beta : ExtGl}
    {roRest : RollBucketList} {restArities : List Nat}
    (hrest : ∀ rb ∈ rollBucketListToList
      (rollinArity folded (logCur - la) la beta roRest).rest,
      ∃ k < restArities.length,
        rb.height = logCur - la - cumLogArity restArities (k + 1)) :
    ∀ rb ∈ rollBucketListToList roRest,
      ∃ k < (la :: restArities).length,
        rb.height = logCur - cumLogArity (la :: restArities) (k + 1) := by
  intro rb hrb
  cases roRest with
  | nil => simp [rollBucketListToList] at hrb
  | cons b tail =>
    unfold rollinArity at hrest
    by_cases hb : b.height = logCur - la
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at hrest
      simp only [rollBucketListToList, List.mem_cons] at hrb
      rcases hrb with rfl | hrb
      · exact ⟨0, by simp, by simp [cumLogArity, hb]⟩
      · obtain ⟨k, hk, hkeq⟩ := hrest rb hrb
        refine ⟨k + 1, by simp; omega, ?_⟩
        rw [cumLogArity_cons_succ, ← Nat.sub_sub]
        exact hkeq
    · have hbf : (b.height == logCur - la) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨k, hk, hkeq⟩ := hrest rb hrb
      refine ⟨k + 1, by simp; omega, ?_⟩
      rw [cumLogArity_cons_succ, ← Nat.sub_sub]
      exact hkeq

/-- An accepted `verifyQueryMulti` uses positive log-arities at most `maxLogArity` summing to at
most `logCur`, and every bucket in `roRest` sits on a round boundary
`logCur - cumLogArity (natListToList las) (k + 1)`. -/
theorem verifyQueryMulti_buckets_hit :
    ∀ (openings : ExtGlListList) (folded : ExtGl) (betas : ExtGlList) (las : NatList)
      (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList)
      (logFinal maxLogArity : Nat),
      (verifyQueryMulti folded betas openings las domIdx logCur roRest logFinal
        maxLogArity).ok ≠ 0 →
      (natListToList las).sum ≤ logCur ∧
        (∀ x ∈ natListToList las, 1 ≤ x ∧ x ≤ maxLogArity) ∧
        ∀ rb ∈ rollBucketListToList roRest,
          ∃ k < (natListToList las).length,
            rb.height = logCur - cumLogArity (natListToList las) (k + 1)
  | .nil, _, betas, las, _, _, roRest, _, _, hok => by
    cases betas <;> cases las <;> cases roRest <;>
      first
      | exact absurd rfl hok
      | simp [natListToList, rollBucketListToList]
  | .cons sibs opRest, folded, betas, las, domIdx, logCur, roRest, logFinal, maxLogArity, hok => by
    cases betas with
    | nil => exact absurd rfl hok
    | cons beta betaRest =>
    cases las with
    | nil => exact absurd rfl hok
    | cons la laRest =>
    unfold verifyQueryMulti at hok
    dsimp only at hok
    by_cases hbad : (la == 0 || decide (la > maxLogArity) || decide (logCur < la)) = true
    · rw [ite_eq_left hbad] at hok; exact absurd rfl hok
    rw [ite_eq_right hbad] at hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    have hstep : ∀ (la' : Nat) (f1 : ExtGl) (idRest : BitList), la = la' →
        (verifyQueryMulti (rollinArity f1 (logCur - la') la' beta roRest).folded betaRest opRest
          laRest idRest (logCur - la') (rollinArity f1 (logCur - la') la' beta roRest).rest
          logFinal maxLogArity).ok ≠ 0 →
        (natListToList (.cons la laRest)).sum ≤ logCur ∧
          (∀ x ∈ natListToList (.cons la laRest), 1 ≤ x ∧ x ≤ maxLogArity) ∧
          ∀ rb ∈ rollBucketListToList roRest,
            ∃ k < (natListToList (.cons la laRest)).length,
              rb.height = logCur - cumLogArity (natListToList (.cons la laRest)) (k + 1) := by
      intro la' f1 idRest hla' hrec
      subst hla'
      obtain ⟨hsum, hpos, hhit⟩ := verifyQueryMulti_buckets_hit opRest _ betaRest laRest idRest
        (logCur - la) _ logFinal maxLogArity hrec
      refine ⟨by simp [natListToList]; omega, ?_, rollinArity_buckets_hit hhit⟩
      simp only [natListToList, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, hpos⟩
    by_cases h1 : la = 1
    · rw [ite_eq_left (by simpa using h1)] at hok
      cases domIdx with
      | nil => exact absurd rfl hok
      | cons b0 idRest =>
        dsimp only at hok
        by_cases hev : (reconEvals2 b0 folded sibs).ok = 0
        · simp [hev] at hok
        rw [ite_eq_right (by simpa using hev)] at hok
        exact hstep 1 _ idRest h1 hok
    rw [ite_eq_right (by simpa using h1)] at hok
    by_cases h2 : la = 2
    · rw [ite_eq_left (by simpa using h2)] at hok
      cases domIdx with
      | nil => exact absurd rfl hok
      | cons b0 id1 =>
        cases id1 with
        | nil => exact absurd rfl hok
        | cons b1 idRest =>
          dsimp only at hok
          by_cases hev : (reconEvals4 (b0 + b1 + b1) folded sibs).ok = 0
          · simp [hev] at hok
          rw [ite_eq_right (by simpa using hev)] at hok
          exact hstep 2 _ idRest h2 hok
    rw [ite_eq_right (by simpa using h2)] at hok
    by_cases h3 : la = 3
    · rw [ite_eq_left (by simpa using h3)] at hok
      cases domIdx with
      | nil => exact absurd rfl hok
      | cons b0 id1 =>
        cases id1 with
        | nil => exact absurd rfl hok
        | cons b1 id2 =>
          cases id2 with
          | nil => exact absurd rfl hok
          | cons b2 idRest =>
            dsimp only at hok
            by_cases hev : (reconEvals8 (b0 + 2 * b1 + 4 * b2) folded sibs).ok = 0
            · simp [hev] at hok
            rw [ite_eq_right (by simpa using hev)] at hok
            exact hstep 3 _ idRest h3 hok
    rw [ite_eq_right (by simpa using h3)] at hok
    exact absurd rfl hok

/-! ## Multi-arity reduced openings in the field model -/

/-- **CertiFRI's reduced opening at round `r` of query `t`, in the field model**: `wsum` over the
opening groups at level `cumLogArity arities r`, at the coset point of that level. -/
theorem toModel_queryRosMulti (params : FriParams) (claims : PcsClaims) (arities : List Nat)
    (sched : TensorSchedule GoldilocksExt3) (proof : PcsProof) (t index r : Nat)
    (hr : r ≤ arities.length) :
    GoldilocksExt3.toModel ((queryRosMulti params (claimShape claims) arities
        (pcsLevelsMulti params claims arities) sched (claimPoints claims) (claimValues claims)
        proof t index).getD r 0) =
      wsum (sched.openWeights.toList.map GoldilocksExt3.toModel)
        (GoldilocksExt3.toModel (cosetPoint (F := Goldilocks)
          (logMaxHeight params.logBlowup (claimShape claims)) (cumLogArity arities r)
          (index >>> cumLogArity arities r)))
        ((levelOpenings params.logBlowup (claimShape claims)
          (logMaxHeight params.logBlowup (claimShape claims)) (cumLogArity arities r)).map
          fun o =>
            (GoldilocksExt3.toModel ((claimPoints claims).getD o.pointIdx 0),
              GoldilocksExt3.toModel (tensorColAcc sched.colWeights
                (claimedRow (claimValues claims) o)
                (openedRow (queryRows proof t) o.batch o.matrix)))) := by
  have hr' : r < arities.length + 1 := Nat.lt_succ_of_le hr
  have hlev : pcsLevelsMulti params claims arities r =
      levelOpenings params.logBlowup (claimShape claims)
        (logMaxHeight params.logBlowup (claimShape claims)) (cumLogArity arities r) := by
    unfold pcsLevelsMulti
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [hr']
  unfold queryRosMulti reducedOpeningsTensorMulti
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hr', ↓reduceDIte, Option.getD_some]
  rw [hlev]
  exact toModel_reducedOpeningTensor sched _ _ (fun o => (claimPoints claims).getD o.pointIdx 0)
    (fun o => claimedRow (claimValues claims) o)
    (fun o => openedRow (queryRows proof t) o.batch o.matrix)

/-- `queryRosMulti` has one entry per folding-round boundary `0 .. arities.length`. -/
theorem size_queryRosMulti (params : FriParams) (shape : ClaimShape) (arities : List Nat)
    (levels : Nat → List OpeningRef) (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3) (proof : PcsProof) (t index : Nat) :
    (queryRosMulti params shape arities levels sched points values proof t index).size =
      arities.length + 1 := by
  unfold queryRosMulti reducedOpeningsTensorMulti
  exact Array.size_ofFn

/-! ## One multi-arity query -/

/-- **The reduced openings of one multi-arity query from the agreement of the openings.** Take the
mirror's buckets after `items` (`BucketsOk`), at strictly decreasing heights ending at the top
domain `n = logMaxHeight params.logBlowup (claimShape claims)`, each landing on a round boundary
`n - cumLogArity arities r` of a positive schedule `arities` with `arities.sum ≤ n`, finalized at
`idx` (`FinRel`) into `b0` and `roRest`. Under `ItemsAgree` with matching tensor weights, `b0`
carries round `0`'s reduced opening, `roRest` satisfies `RollRel` along `arities` against rounds
`1 .. arities.length`, and no opening point equals the query's coset point. -/
theorem rosAgreeMulti_core {params : FriParams} {claims : PcsClaims} {arities : List Nat}
    {proof : PcsProof} {sched : TensorSchedule GoldilocksExt3} {t idx : Nat}
    {zeta z0 : ExtGl} {Wl cw : List Fp3Model} {items : List OpenItem} {bs : BucketList}
    {b0 : RollBucket} {roRest : RollBucketList}
    (hWl : Wl = sched.openWeights.toList.map GoldilocksExt3.toModel)
    (hcw : cw = sched.colWeights.toList.map GoldilocksExt3.toModel)
    (hB : BucketsOk Wl items bs)
    (hsort : (bucketHeights bs).Pairwise (· > ·))
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup (claimShape claims))
    (hpos : ∀ x ∈ arities, 0 < x)
    (hhits : ∀ h ∈ bucketHeights bs, ∃ r ≤ arities.length,
      h + cumLogArity arities r = logMaxHeight params.logBlowup (claimShape claims))
    (htop : logMaxHeight params.logBlowup (claimShape claims) ∈ bucketHeights bs)
    (hfin : LRel (FinRel zeta z0 params.logBlowup
      (logMaxHeight params.logBlowup (claimShape claims)) idx)
      (bucketsToList bs) (b0 :: rollBucketListToList roRest))
    (hag : ItemsAgree cw params.logBlowup (claimShape claims) (claimPoints claims)
      (claimValues claims) (queryRows proof t) zeta z0 items) :
    b0.ro = extGlOf ((queryRosMulti params (claimShape claims) arities
      (pcsLevelsMulti params claims arities) sched (claimPoints claims) (claimValues claims)
      proof t idx).getD 0 0) ∧
    RollRel (logMaxHeight params.logBlowup (claimShape claims)) arities roRest
      ((queryRosMulti params (claimShape claims) arities (pcsLevelsMulti params claims arities)
        sched (claimPoints claims) (claimValues claims) proof t idx).toList.drop 1) ∧
    (pointRefs params.logBlowup (claimShape claims)).zipIdx.all (fun (q, pointIdx) =>
      !((claimPoints claims).getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup (claimShape claims))
          (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)
          (idx >>> (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)) == 0))
      = true := by
  set n := logMaxHeight params.logBlowup (claimShape claims)
  set lb := params.logBlowup
  set ros := queryRosMulti params (claimShape claims) arities (pcsLevelsMulti params claims arities)
    sched (claimPoints claims) (claimValues claims) proof t idx with hros
  let g : Nat → GoldilocksExt3 := fun h =>
    reducedOpeningTensor sched (cosetPoint (F := Goldilocks) n (n - h) (idx >>> (n - h)))
      ((levelOpenings lb (claimShape claims) n (n - h)).zipIdx.map fun (o, oIdx) =>
        (oIdx, (claimPoints claims).getD o.pointIdx 0, claimedRow (claimValues claims) o,
          openedRow (queryRows proof t) o.batch o.matrix))
  have hros_at : ∀ r, r ≤ arities.length → ros.getD r 0 = g (n - cumLogArity arities r) := by
    intro r hr
    have hr' : r < arities.length + 1 := Nat.lt_succ_of_le hr
    have hc : cumLogArity arities r ≤ n := le_trans (cumLogArity_le_sum arities r) hsum
    have hsub : n - (n - cumLogArity arities r) = cumLogArity arities r := by omega
    rw [hros]
    unfold queryRosMulti reducedOpeningsTensorMulti pcsLevelsMulti
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hr', ↓reduceDIte,
      Option.getD_some, g, hsub, n, lb]
  have hle_bs : ∀ h ∈ bucketHeights bs, h ≤ n := fun h hh => by
    obtain ⟨r, -, hr⟩ := hhits h hh
    omega
  have hitemsle : ∀ i ∈ items, i.1 ≤ n := fun i hi => hle_bs _ (hB.mem i hi)
  have hkey : ∀ h, h ≤ n → GoldilocksExt3.toModel (g h) =
      wsum Wl (queryPt n idx h)
        ((itemsAt h items).map fun c => (slotPt zeta z0 lb h c.1, c.2)) := by
    intro h hhn
    dsimp only [g]
    rw [toModel_reducedOpeningTensor sched _ _ (fun o => (claimPoints claims).getD o.pointIdx 0)
      (fun o => claimedRow (claimValues claims) o)
      (fun o => openedRow (queryRows proof t) o.batch o.matrix)]
    have hlev := levelOpenings_of_itemsAgree hag hitemsle (j := n - h) (Nat.sub_le _ _)
    rw [show n - (n - h) = h by omega] at hlev
    have hx : GoldilocksExt3.toModel (cosetPoint (F := Goldilocks) n (n - h) (idx >>> (n - h))) =
        queryPt n idx h := toModel_cosetPoint _ _ _
    rw [hx, ← hWl, ← hlev]
    congr 1
    apply List.map_congr_left
    intro o _
    rw [toModel_tensorColAcc, ← hcw]
  have hbucket : ∀ b rb, b ∈ bucketsToList bs → FinRel zeta z0 lb n idx b rb →
      rb.ro = extGlOf (g b.height) := by
    intro b rb hb hf
    have hle := hle_bs b.height (List.mem_map_of_mem hb)
    apply eq_extGlOf_of_toFp3 hf.2.1
    rw [finRel_items (hB.each b hb) hf hB.slot, hkey b.height hle, wsum_itemsAt]
  have hempty : ∀ h, h ≤ n → h ∉ bucketHeights bs → g h = 0 := by
    intro h hhn hnot
    have hit : itemsAt h items = [] := by
      unfold itemsAt
      rw [List.filter_eq_nil_iff.mpr ?_, List.map_nil]
      intro i hi
      simp only [beq_iff_eq]
      intro he
      exact hnot (he ▸ hB.mem i hi)
    have h0 := hkey h hhn
    rw [hit] at h0
    simp only [List.map_nil, wsum, List.zipIdx_nil, List.sum_nil] at h0
    exact Ix.Cert.MultiStark.goldilocksExt3_toModel_injective
      (h0.trans GoldilocksExt3.toModel_zero.symm)
  have hheights := lrel_finRel_heights hfin
  rw [List.map_cons] at hheights
  have hsort' := hsort
  unfold bucketHeights at hsort' htop hle_bs
  rw [← hheights] at hsort' htop hle_bs
  rw [List.pairwise_cons] at hsort'
  have hb0h : b0.height = n := by
    have h1 := hle_bs b0.height List.mem_cons_self
    rcases List.mem_cons.mp htop with h | h
    · exact h.symm
    · obtain ⟨rb, hrb, he⟩ := List.mem_map.mp h
      have := hsort'.1 _ (List.mem_map_of_mem hrb)
      omega
  obtain ⟨bfirst, hbf, hfb0⟩ := lrel_exists_of_mem_right hfin b0 List.mem_cons_self
  refine ⟨?_, ?_, ?_⟩
  · rw [hros_at 0 (Nat.zero_le _), cumLogArity_zero, Nat.sub_zero,
      hbucket bfirst b0 hbf hfb0, ← hfb0.1, hb0h]
  · rw [toList_drop_one ros 0 arities.length (size_queryRosMulti _ _ _ _ _ _ _ _ _ _)]
    have hlist : ((List.range arities.length).map fun k => ros.getD (k + 1) 0) =
        (List.range arities.length).map fun k => g (n - cumLogArity arities (k + 1)) := by
      apply List.map_congr_left
      intro k hk
      exact hros_at (k + 1) (Nat.succ_le_of_lt (List.mem_range.mp hk))
    rw [hlist]
    apply rollRel_of_heightsMulti g arities n roRest hsum hpos
    · have := hsort'.2
      rwa [List.pairwise_map] at this
    · intro rb hrb
      have hmem : rb.height ∈ bucketHeights bs := by
        unfold bucketHeights; rw [← hheights]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hrb)
      obtain ⟨r, hr, hreq⟩ := hhits rb.height hmem
      have hlt : rb.height < n := by
        have := hsort'.1 rb.height (List.mem_map_of_mem hrb)
        omega
      cases r with
      | zero =>
        rw [cumLogArity_zero, Nat.add_zero] at hreq
        omega
      | succ k =>
        exact ⟨k, by omega, by omega⟩
    · intro rb hrb
      obtain ⟨b, hb, hf⟩ := lrel_exists_of_mem_right hfin rb (List.mem_cons_of_mem _ hrb)
      rw [hbucket b rb hb hf, hf.1]
    · intro h _ h2 hne
      apply hempty h (Nat.le_of_lt h2)
      unfold bucketHeights
      rw [← hheights]
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · omega
      · obtain ⟨rb, hrb, he⟩ := List.mem_map.mp hm
        exact hne rb hrb he
  · rw [List.all_eq_true]
    intro ⟨q, k⟩ hmem
    obtain ⟨o, ho, hoh, hok⟩ := exists_openingRef_of_pointRef hmem
    have hc : (o.logHeight, GoldilocksExt3.toModel ((claimPoints claims).getD o.pointIdx 0),
        colAccModel cw ((claimedRow (claimValues claims) o).toList.map GoldilocksExt3.toModel)
          ((openedRow (queryRows proof t) o.batch o.matrix).toList.map Goldilocks.toZMod)) ∈
        ptItems zeta z0 lb items := by
      rw [← hag]
      exact List.mem_map_of_mem ho
    obtain ⟨i, hi, hie⟩ := List.mem_map.mp hc
    simp only [Prod.mk.injEq] at hie
    obtain ⟨hih, hip, -⟩ := hie
    obtain ⟨b, hb, hbh⟩ := List.mem_map.mp (hB.mem i hi)
    obtain ⟨rb, -, hf⟩ := lrel_exists_of_mem hfin b hb
    have hne := hf.2.2.1 i.2.1 (hB.slot i hi)
    rw [hbh, hip, hih, hok, hoh] at hne
    have hx : GoldilocksExt3.toModel (cosetPoint (F := Goldilocks) n (n - q.logHeight)
        (idx >>> (n - q.logHeight))) = queryPt n idx q.logHeight := toModel_cosetPoint _ _ _
    simp only [Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro hbeq
    apply hne
    have := (GoldilocksExt3.beq_iff_toModel _ _).mp hbeq
    rw [GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_zero, hx] at this
    exact this

/-! ## `MirrorRosAgreeMulti` -/

private theorem prepRows_unique {prepOpt : PreprocessedOpt} {io3 : BatchMultiOpeningList}
    {p₁ p₂ : U64List3} (h₁ : PrepRows prepOpt io3 p₁) (h₂ : PrepRows prepOpt io3 p₂) :
    p₁ = p₂ := by
  cases prepOpt with
  | noPreprocessed => exact h₁.2.trans h₂.2.symm
  | somePreprocessed _ =>
    obtain ⟨b₁, hb₁, hp₁⟩ := h₁
    obtain ⟨b₂, hb₂, hp₂⟩ := h₂
    obtain rfl : b₁ = b₂ := by simpa using hb₁.symm.trans hb₂
    exact hp₁.trans hp₂.symm

/-- **`MirrorRosAgreeMulti` from the agreement of the openings.** For an accepted mirror PCS check
under pinning, CertiFRI parameters with the mirror's `logBlowup` and query count, a schedule
`arities` matching the proof's extracted step arities, claims with `logMaxHeight = a.logGmax` and
the mirror's log-degrees (`ShapeDegrees`), `pcsLayoutOk`, and `PcsItemsAgree`,
`MirrorRosAgreeMulti` holds. -/
theorem mirrorRosAgreeMulti_of_items {a : PcsArgs} {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof} (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hlay : pcsLayoutOk a params claims = true)
    (hitems : PcsItemsAgree a params claims proof) :
    MirrorRosAgreeMulti a params claims arities proof := by
  intro ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb
  obtain ⟨boS1', boS2', boQ', io3', p', hio', hprep', hloop⟩ := accepts_queryLoop hacc
  obtain ⟨rfl, rfl, rfl, rfl⟩ : boS1 = boS1' ∧ boS2 = boS2' ∧ boQ = boQ' ∧ io3 = io3' := by
    simpa using hio.symm.trans hio'
  obtain rfl := prepRows_unique hprep hprep'
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
    a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
    a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop t (by omega)
  obtain ⟨-, -, b0', roRest', hrb', hb0h, hvq, -⟩ := verifyOneQuery_spec hq
  obtain ⟨rfl, rfl⟩ : b0 = b0' ∧ roRest = roRest' := by simpa using hrb.symm.trans hrb'
  obtain ⟨hsum, hpos, hrbhits⟩ := verifyQueryMulti_buckets_hit _ _ _ _ _ _ _ _ _ hvq
  rw [har] at hsum hpos hrbhits
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨-, -⟩, hW⟩, hO⟩ := hlay
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  set Wl := (extGlListToList a.openWeights).map toF3 with hWldef
  set cw := (extGlListToList a.colWeights).map toF3 with hcwdef
  have hWl : Wl = ch.schedule.openWeights.toList.map GoldilocksExt3.toModel := by
    rw [hWldef, PcsArgs.openWeights, tensorWeights_model _ ch.schedule.openChallenges.toList _
      (map_toF3_of_lrel hag.open_), hw.2, hO]
    rfl
  have hcw : cw = ch.schedule.colWeights.toList.map GoldilocksExt3.toModel := by
    rw [hcwdef, PcsArgs.colWeights, tensorWeights_model _ ch.schedule.colChallenges.toList _
      (map_toF3_of_lrel hag.col), hw.1, hW]
    rfl
  have hsorted := collectHeightsDesc_sorted a.logDegrees .nil a.logBlowup List.Pairwise.nil
  have hinit : BucketsOk Wl [] a.initBuckets :=
    bucketsOk_buildInitBuckets a.openWeights a.heights
      (hsorted.imp fun h => Nat.ne_of_gt h)
  obtain ⟨hB, hheights⟩ := queryBuckets_spec Wl hqb hinit
  generalize hQB : queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
    (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
    a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning = qb
    at hqb hfin hrb hB hheights
  rw [show a.heightInfos = buildHeightInfos a.heights a.logBlowup a.zeta from rfl] at hfin hrb
  rw [show bucketHeights a.initBuckets = natListToList a.heights from
    bucketHeights_buildInitBuckets _ _] at hheights
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hbits : bitsAt a.indices t =
      bitsOfNat a.logGmax (ch.indices.getD t 0 >>> (a.logGmax - a.logGmax)) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hag.indices hag.valid t
      (by omega), Nat.sub_self, Nat.shiftRight_zero]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [hbits, hpin] at hfin hrb
  have hmemH : ∀ h ∈ natListToList a.heights, ∃ ld ∈ natListToList a.logDegrees,
      h = ld + a.logBlowup := by
    intro h hh
    rcases mem_collectHeightsDesc_inv a.logDegrees .nil a.logBlowup h hh with hh | hh
    · simp [natListToList] at hh
    · exact hh
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hle : ∀ h ∈ natListToList a.heights, h ≤ a.logGmax := by
    intro h hh
    obtain ⟨ld, hld, rfl⟩ := hmemH h hh
    rw [← hn, hmaxeq, hlb]
    exact le_foldr_max_of_mem (List.mem_map_of_mem hld)
  have hfr := finalizeBuckets_spec a.zeta a.z0 a.logBlowup a.logGmax (ch.indices.getD t 0)
    (by omega) a.heights _ a.logGmax hheights hsorted hle le_rfl hfin
  rw [hrb] at hfr
  have hbh := lrel_finRel_heights hfr
  rw [rollBucketListToList, List.map_cons] at hbh
  have hhits : ∀ h ∈ bucketHeights qb.buckets, ∃ r ≤ arities.length,
      h + cumLogArity arities r = logMaxHeight params.logBlowup (claimShape claims) := by
    intro h hh
    rw [hn]
    unfold bucketHeights at hh
    rw [← hbh, List.mem_cons] at hh
    rcases hh with rfl | hm
    · exact ⟨0, Nat.zero_le _, by simp [hb0h]⟩
    · obtain ⟨rb, hrbm, rfl⟩ := List.mem_map.mp hm
      obtain ⟨k, hk, hkeq⟩ := hrbhits rb hrbm
      have hcle : cumLogArity arities (k + 1) ≤ a.logGmax :=
        le_trans (cumLogArity_le_sum arities (k + 1)) hsum
      exact ⟨k + 1, hk, by omega⟩
  have htop : logMaxHeight params.logBlowup (claimShape claims) ∈ bucketHeights qb.buckets := by
    rw [hn]
    unfold bucketHeights
    rw [← hbh, List.mem_cons]
    exact Or.inl hb0h.symm
  have hag' := hitems boS1 boS2 boQ io3 p hio hprep t ht (by rw [hQB]; exact hqb) cw
  rw [← hn, ← hlb] at hfr
  have hsorted' : (bucketHeights qb.buckets).Pairwise (· > ·) := by
    rw [hheights]; exact hsorted
  obtain ⟨h1, h2, h3⟩ := rosAgreeMulti_core (sched := ch.schedule) (idx := ch.indices.getD t 0)
    hWl hcw hB hsorted' (by rw [hn]; exact hsum) (fun x hx => (hpos x hx).1) hhits htop hfr hag'
  exact ⟨h1, by rwa [← hn], h3⟩

/-! ## Pinned opening claims -/

/-- **`PcsItemsAgree` at CertiFRI's pinned opening claims**, independent of the folding schedule
and `logFinalPolyLen`. -/
theorem pcsItemsAgree_of_pinnedWith {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)}
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup)
    (hn33 : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) < 33)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsItemsAgree a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  intro boS1 boS2 boQ io3 p hio hprep t _ hqb cw
  rw [hpin] at hqb
  obtain ⟨s1, s2, s3, sP⟩ := queryBuckets_shape hqb
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hld33 : ∀ ld ∈ natListToList a.logDegrees, ld < 33 := by
    intro ld hld
    have := le_foldr_max_of_mem (List.mem_map_of_mem (f := (· + params.logBlowup)) hld)
    rw [← hmaxeq] at this
    omega
  have hsh' := hsh
  unfold Stark.shapeOkWith at hsh'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at hsh'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsh'
  have hLDlen : (natListToList a.logDegrees).length = P.logDegrees.size := by
    rw [hLD, Array.length_toList]
  have hfl : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      natListToList a.logDegrees =
        ((activeIndices P.active).zipIdx.map fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)).map
          (·.1) := by
    intro R
    rw [List.map_map, hLD]
    exact (zipIdx_map_getD _ _ _ hlen.symm).symm
  have hmem : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      ∀ q ∈ (activeIndices P.active).zipIdx.map (fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)),
        q.1 < 33 := by
    intro R q hq
    apply hld33
    rw [hfl R]
    exact List.mem_map_of_mem hq
  have hio' := hF.2.2.1
  rw [hio] at hio'
  simp only [batchOpeningListToList] at hio'
  cases hIO : P.openingProof.inputOpenings.toList with
  | nil => rw [hIO] at hio'; exact absurd hio' id
  | cons O1 r1 =>
  cases r1 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2 id
  | cons O2 r2 =>
  cases r2 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2.2 id
  | cons O3 rest =>
  rw [hIO] at hio'
  obtain ⟨hO1, hO2, hO3, hrest⟩ := hio'
  have hg : ∀ (b : Nat) (O : BatchOpening Goldilocks (PrunedPaths Digest)),
      P.openingProof.inputOpenings.toList[b]? = some O →
      (queryRows P.openingProof t).getD b #[] = O.openedValues.getD t #[] :=
    fun b O h => queryRows_getD P.openingProof t b h
  have r1 := rowsAgree_of_words (queryRows P.openingProof t) 0 _ (hg 0 O1 (by rw [hIO]; rfl)) 3 0
    a.logDegrees _ a.stage1 s1 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO1.1 t)
  have r2 := rowsAgree_of_words (queryRows P.openingProof t) 1 _ (hg 1 O2 (by rw [hIO]; rfl)) 2 0
    a.logDegrees _ a.stage2 s2 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO2.1 t)
  have r3 := rowsAgree_of_words (queryRows P.openingProof t) 2 _ (hg 2 O3 (by rw [hIO]; rfl)) 1 0
    a.logDegrees _ a.qOpened s3 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO3.1 t)
  have hcl := toList_openingClaimsPinned sys P ζ z0 pins
  have hsz2 : (activeIndices P.active).length = P.stage2Opened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s2, hS2.length_eq, Array.length_toList]
  have hsz3 : (activeIndices P.active).length = P.quotientOpened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s3, hQ.length_eq, Array.length_toList]
  have h1 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, stage1Rows sys P pins x.1 x.2)) a.logDegrees _ a.stage1
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun ci pos => stage1Rows sys P pins ci pos) q hq)).1⟩)
    (hfl (fun ci pos => stage1Rows sys P pins ci pos))
    (by rw [List.map_map]; exact hS1) s1
  have e2 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])).map (·.2) =
      P.stage2Opened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz2
  have e3 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])).map (·.2) =
      P.quotientOpened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz3
  have h2 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 2
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])) a.logDegrees _ a.stage2
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.stage2Opened.getD pos #[]) q hq)).2.1⟩)
    (hfl (fun _ pos => P.stage2Opened.getD pos #[]))
    (by rw [e2]; exact hS2) s2
  have h3 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 1
    (fun _ => [ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])) a.logDegrees _ a.qOpened
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.quotientOpened.getD pos #[]) q hq)).2.2⟩)
    (hfl (fun _ pos => P.quotientOpened.getD pos #[]))
    (by rw [e3]; exact hQ) s3
  rw [hlb]
  refine itemsAgree_of_rounds cw a.zeta a.z0 a.logBlowup
    (widthsUniform_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins) hcl h1 r1 h2 r2 h3 r3
    ?_
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hFix
    exact hFix
  | somePreprocessed round =>
    rw [hpo] at hFix sP hprep
    obtain ⟨c4, fl, hc4, hm4, hld4, hr4⟩ := hFix
    obtain ⟨boP, rfl, rfl⟩ := hprep
    cases rest with
    | nil => exact absurd hrest id
    | cons O4 _ =>
    obtain ⟨hO4, -⟩ := hrest
    refine ⟨c4, hc4, ?_, ?_⟩
    · rw [hm4]
      refine claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
        (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0]) fl _ _ round
        (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup ?_).1⟩) hld4 hr4 sP
      apply hld33
      apply mem_prepLds
      rw [hld4]
      exact List.mem_map_of_mem hq
    · exact rowsAgree_of_words (queryRows P.openingProof t) 3 _ (hg 3 O4 (by rw [hIO]; rfl)) 3 0
        _ _ round sP (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO4.1 t)

/-- **`MirrorRosAgreeMulti` at CertiFRI's pinned opening claims**, parameterized by `qlog`. -/
theorem mirrorRosAgreeMulti_of_pinnedWith {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    MirrorRosAgreeMulti a params (openingClaimsPinned sys P ζ z0 pins) arities P.openingProof := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  exact mirrorRosAgreeMulti_of_items hacc hpin hlb hnq har hn hsd hlay
    (pcsItemsAgree_of_pinnedWith hpin hlb (by omega) hsd hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1
      hFix)

/-- `mirrorRosAgreeMulti_of_pinnedWith` with the shipped shape check `Stark.quotientLog`. -/
theorem mirrorRosAgreeMulti_of_pinned {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    (hsh : Stark.shapeOk sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    MirrorRosAgreeMulti a params (openingClaimsPinned sys P ζ z0 pins) arities P.openingProof :=
  mirrorRosAgreeMulti_of_pinnedWith (qlog := Stark.quotientLog) hacc hpin hlb hnq har hn hsd hlay
    hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- **Every multi-arity query of CertiFRI's tensor check at the pinned claims, from the mirror.**
Combines `pcsQueriesAgreeMultiW_of_rosAgree` and `mirrorRosAgreeMulti_of_pinnedWith` for an
arbitrary folding schedule `arities` and arbitrary `logFinalPolyLen`. -/
theorem pcsQueriesAgreeMultiW_of_pinned {a : PcsArgs} (hacc : a.Accepts) {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hF : FriRel a.opening P.openingProof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hin : PcsInputAgree a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof)
    (hpin : a.pinning = 1)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsQueriesAgreeMultiW a params (openingClaimsPinned sys P ζ z0 pins) arities P.openingProof :=
  pcsQueriesAgreeMultiW_of_rosAgree hacc hF hlb hfp hnq har hn hin
    (mirrorRosAgreeMulti_of_pinnedWith hacc hpin hlb hnq har hn hsd hlay hz hz0 hsh hfixed hpins
      hLD hS2 hQ hF hS1 hFix)

end WireBridge
