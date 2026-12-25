import IxCCAiur.Compression.WireBridge.MirrorClosed

/-! # The layout of the input openings from the mirror (`WireBridge.ProofLayoutDerived`)

`proofLayoutOk shape proof` asks for one input batch of the opening proof per batch of the claim
shape, and in batch `b`, at every query, one opened row per matrix of `shape[b]`. For a shard of
a batch the mirror's root verifier accepts, with the shard's proof passing `shapeOk`, it holds at
the shape of CertiFRI's pinned claims (`proofLayoutOk_of_root`):

* the mirror's accepted PCS check opens three trace batches and, exactly with a fixed round, a
  fourth; at every query its trace batches have one row per log-degree and its fixed batch one row
  per entry of `heightsPrep` (`accepts_rowCounts`, from `queryLoop_len`);
* `FriRel` carries these counts to CertiFRI's input openings (`opening_rows`, `rows_of_lrel`);
* the claim shape is `starkShapePinned` (`claimShape_openingClaimsPinnedWith`), whose first three
  batches have one matrix per active circuit, that is per log-degree (`shapeOk`); the claims after
  the first three are empty without a fixed round and one batch with one matrix per entry of
  `prepLds` with one (`FixedClaimsRel`, `fixedClaimsRel_of_pinned`), and `prepLds` and
  `heightsPrep` have the same length (`natListLen_heightsPrep`).

`proofLayoutOk_of_accepts` composes these for related PCS arguments, `proofLayoutOk_of_shard` for
a shard the mirror accepts, and `proofLayoutOk_of_root` for every shard of an accepted batch.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark

/-! ## The mirror's row counts -/

/-- **The row counts of an accepted mirror PCS check**: three trace batches whose opened rows at
every query number the log-degrees, and a fourth batch exactly with a fixed round, whose opened
rows at every query number the heights `heightsPrep` of the fixed traces. -/
theorem accepts_rowCounts {a : PcsArgs} (hok : a.Accepts) :
    ∃ boS1 boS2 boQ io3,
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      (∀ q ∈ u64List3ToList boS1.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (∀ q ∈ u64List3ToList boS2.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (∀ q ∈ u64List3ToList boQ.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (a.prepOpt = .noPreprocessed → io3 = .nil) ∧
      (∀ r, a.prepOpt = .somePreprocessed r → ∃ boP, io3 = .cons boP .nil ∧
        ∀ q ∈ u64List3ToList boP.openedValues,
          u64ListListLen q = natListLen (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) := by
  unfold PcsArgs.Accepts pcsFriVerify at hok
  dsimp only at hok
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact h
  have hok := hstep (hstep (hstep (hstep (hstep hok))))
  generalize hcolEq : sampleExtN _ _ = colRes at hok
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at hok
  generalize hopenEq : sampleExtN colRes.state _ = openRes at hok
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at hok
  generalize hbetaEq : pcsBetas openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at hok
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
  generalize hqpwEq : pcsCheckWitness _ a.opening.queryPowWitness a.queryPowBits = qpwRes at hok
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
  set logGmax := sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
    (a.logBlowup + a.logFinalPolyLen)
  by_cases hgm : logGmax ≥ 33
  · rw [ite_eq_left hgm] at hok; cases hok
  rw [ite_eq_right hgm] at hok
  by_cases hhf : heightsFit a.logDegrees a.logBlowup logGmax = 0
  · simp [hhf] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at hok
  set hall := heightsAll a.logDegrees a.logBlowup
  set indices := sampleQueryIndices qpwRes.state a.numQueries logGmax
  cases hio : a.opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok
  dsimp only at hok
  refine ⟨boS1, boS2, boQ, io3, rfl, ?_⟩
  by_cases hs1 : mmcsVerifyMulti a.s1c boS1.openedValues hall indices boS1.openingProof logGmax = 0
  · simp [hs1] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
  by_cases hs2 : mmcsVerifyMulti a.s2c boS2.openedValues hall indices boS2.openingProof logGmax = 0
  · simp [hs2] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
  by_cases hsq : mmcsVerifyMulti a.qc boQ.openedValues hall indices boQ.openingProof logGmax = 0
  · simp [hsq] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at hok
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hok
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, -⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      exact ⟨h1, h2, h3, fun _ => rfl, fun r hr => by cases hr⟩
  | somePreprocessed round =>
    rw [hpo] at hok
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      by_cases hp0 : mmcsVerifyMulti a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits indices
            (logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 0
      · simp [hp0] at hok
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, h4⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      refine ⟨h1, h2, h3, fun h => (by cases h), fun r hr => ?_⟩
      cases hr
      exact ⟨boP, rfl, h4 round rfl⟩

/-- The fixed traces' heights and log-degrees are one per position with a fixed index. -/
theorem natListLen_heightsPrep (lb : Nat) :
    ∀ (lds : NatList) (pis : OptIdxList),
      natListLen (heightsPrep lds lb pis) = natListLen (prepLds lds pis)
  | .nil, _ => by simp [heightsPrep, prepLds]
  | .cons _ _, .nil => by simp [heightsPrep, prepLds]
  | .cons _ lds, .cons .noIdx pis => by
    simp only [heightsPrep, prepLds]
    exact natListLen_heightsPrep lb lds pis
  | .cons _ lds, .cons (.someIdx _) pis => by
    simp only [heightsPrep, prepLds, natListLen]
    rw [natListLen_heightsPrep lb lds pis]

theorem natListLen_toList : ∀ l : NatList, (natListToList l).length = natListLen l
  | .nil => rfl
  | .cons _ rest => by
    simp only [natListToList, natListLen, List.length_cons, natListLen_toList rest]
    omega

/-! ## Carrying the counts to CertiFRI's openings -/

/-- A CertiFRI opening related to a mirror opening whose rows at every query number `c` has `c`
rows at every query. -/
theorem opening_rows {o : BatchMultiOpening} {O : BatchOpening Goldilocks (PrunedPaths Digest)}
    (h : OpeningRel o O) {c : Nat}
    (hc : ∀ q ∈ u64List3ToList o.openedValues, u64ListListLen q = c) :
    ∀ r ∈ O.openedValues, r.size = c := by
  intro r hr
  obtain ⟨q, hq, hqr⟩ := pcs_lrel_mem h.1 (Array.mem_toList_iff.mpr hr)
  rw [← Array.length_toList, ← hqr.length_eq, ← u64ListListLen_eq, hc q hq]

theorem lrel_getElem_some_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {l : Nat} {b : β}, bs[l]? = some b →
      ∃ a, as[l]? = some a ∧ R a b
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _ => absurd h id
  | a :: _, _ :: _, h, 0, _, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact ⟨a, rfl, h.1⟩
  | _ :: as, _ :: bs, h, l + 1, _, hb => by
    simp only [List.getElem?_cons_succ] at hb ⊢
    exact lrel_getElem_some_right h.2 hb

/-- **Row counts through `LRel OpeningRel`**: if the mirror's batch `b` has `cs[b]` rows at every
query, so has CertiFRI's. -/
theorem rows_of_lrel {ms : List BatchMultiOpening}
    {Os : List (BatchOpening Goldilocks (PrunedPaths Digest))} (h : LRel OpeningRel ms Os)
    {cs : List Nat}
    (hc : ∀ (b : Nat) (m : BatchMultiOpening) (c : Nat), ms[b]? = some m → cs[b]? = some c →
      ∀ q ∈ u64List3ToList m.openedValues, u64ListListLen q = c) :
    ∀ (b : Nat) (O : BatchOpening Goldilocks (PrunedPaths Digest)) (c : Nat), Os[b]? = some O →
      cs[b]? = some c → ∀ r ∈ O.openedValues, r.size = c := by
  intro b O c hO hcb
  obtain ⟨m, hm, hmO⟩ := lrel_getElem_some_right h hO
  exact opening_rows hmO (hc b m c hm hcb)

/-- **`proofLayoutOk` from row counts**: one input batch per batch of the shape, and in batch `b`
at every query as many rows as `shape[b]` has matrices. -/
theorem proofLayoutOk_of_counts {shape : ClaimShape} {proof : PcsProof}
    (hsz : proof.inputOpenings.size = shape.length)
    (hrow : ∀ (b : Nat) (O : BatchOpening Goldilocks (PrunedPaths Digest)) (c : Nat),
      proof.inputOpenings.toList[b]? = some O → (shape.map List.length)[b]? = some c →
      ∀ r ∈ O.openedValues, r.size = c) :
    proofLayoutOk shape proof = true := by
  unfold proofLayoutOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨hsz, fun b hb => ?_⟩
  have hb' : b < proof.inputOpenings.size := hsz ▸ hb
  rw [Array.getElem?_eq_getElem hb']
  simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq]
  intro r hr
  refine hrow b _ _ (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hb']) ?_ r hr
  rw [List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hb, Option.getD_some]


/-! ## The shape side -/

/-- The first three batches of `starkShapePinned` have one matrix per active circuit. -/
theorem lengths_starkShapePinned {F D : Type} (sys : System F D) (d : Nat) (active : Array Bool)
    (lds : Array Nat) :
    ∃ R, (starkShapePinned sys d active lds).map List.length =
      (activeIndices active).length :: (activeIndices active).length ::
        (activeIndices active).length :: R := by
  unfold starkShapePinned traceShapes
  cases sys.preprocessedCommit with
  | none => exact ⟨[], by simp⟩
  | some _ => exact ⟨[(fixedShapesPinned sys (activeIndices active) lds).length], by simp⟩

theorem lengths_claimShape (claims : PcsClaims) :
    (claimShape claims).map List.length = claims.toList.map (·.matrices.size) := by
  simp [claimShape, Function.comp_def]

/-! ## One shard -/

/-- **`proofLayoutOk` from the mirror's accepted PCS check.** For PCS arguments the mirror
accepts, a CertiFRI opening proof related to the mirror's (`FriRel`), and claims whose first
three batches have one matrix per log-degree and whose batches after the first three are the
mirror's fixed round (`FixedClaimsRel`), the opening proof has the layout of the claims. -/
theorem proofLayoutOk_of_accepts {pa : PcsArgs} (hacc : pa.Accepts) {proof : PcsProof}
    (hF : FriRel pa.opening proof) {claims : PcsClaims} {ζ z0 : GoldilocksExt3}
    (hA : (claimShape claims).map List.length =
      natListLen pa.logDegrees :: natListLen pa.logDegrees :: natListLen pa.logDegrees ::
        (claims.toList.drop 3).map (·.matrices.size))
    (hFix : FixedClaimsRel pa.logDegrees pa.prepIndices ζ z0 (claims.toList.drop 3) pa.prepOpt) :
    proofLayoutOk (claimShape claims) proof = true := by
  obtain ⟨boS1, boS2, boQ, io3, hio, h1, h2, h3, hn, hs⟩ := accepts_rowCounts hacc
  have hL := hF.2.2.1
  rw [hio] at hL
  have hlen := hL.length_eq
  have hshl : (claimShape claims).length = ((claimShape claims).map List.length).length :=
    (List.length_map _).symm
  cases hpo : pa.prepOpt with
  | noPreprocessed =>
    have hio3 := hn hpo
    subst hio3
    rw [hpo] at hFix
    have hd : claims.toList.drop 3 = [] := hFix
    rw [hd] at hA
    refine proofLayoutOk_of_counts ?_ ?_
    · rw [hshl, hA, ← Array.length_toList, ← hlen]
      rfl
    · rw [hA]
      refine rows_of_lrel hL ?_
      intro b m c hm hc
      match b with
      | 0 =>
        simp only [batchOpeningListToList, List.getElem?_cons_zero, Option.some.injEq] at hm hc
        subst hm hc; exact h1
      | 1 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h2
      | 2 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h3
      | _ + 3 => simp at hc
  | somePreprocessed r =>
    obtain ⟨boP, hio3, h4⟩ := hs r hpo
    subst hio3
    rw [hpo] at hFix
    obtain ⟨c4, fl, hd, hmat, hlds, -⟩ := hFix
    have hc4 : c4.matrices.size =
        natListLen (heightsPrep pa.logDegrees pa.logBlowup pa.prepIndices) := by
      rw [natListLen_heightsPrep, ← natListLen_toList, hlds, List.length_map, ← Array.length_toList,
        hmat, List.length_map]
    rw [hd] at hA
    simp only [List.map_cons, List.map_nil] at hA
    rw [hc4] at hA
    refine proofLayoutOk_of_counts ?_ ?_
    · rw [hshl, hA, ← Array.length_toList, ← hlen]
      rfl
    · rw [hA]
      refine rows_of_lrel hL ?_
      intro b m c hm hc
      match b with
      | 0 =>
        simp only [batchOpeningListToList, List.getElem?_cons_zero, Option.some.injEq] at hm hc
        subst hm hc; exact h1
      | 1 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h2
      | 2 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h3
      | 3 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h4
      | _ + 4 => simp at hc

/-- **The claim lengths of the pinned claims**: under `shapeOk`, `FixedOk` and `shardPinsOk`, the
first three batches of `openingClaimsPinned` have one matrix per log-degree of the proof. -/
theorem lengths_openingClaimsPinned {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk) (ζ z0 : GoldilocksExt3)
    {pins : Array (Array GoldilocksExt3)} (hpins : shardPinsOk sys P.active pins = true) :
    (claimShape (openingClaimsPinned sys P ζ z0 pins)).map List.length =
      P.logDegrees.size :: P.logDegrees.size :: P.logDegrees.size ::
        ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3).map (·.matrices.size) := by
  have hshape := claimShape_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins
  obtain ⟨R, hR⟩ := lengths_starkShapePinned sys (ExtensionOps.degree (F := Goldilocks)
    (EF := GoldilocksExt3)) P.active P.logDegrees
  obtain ⟨-, hlds, -, -⟩ := shapeOk_facts hsh
  have hC := lengths_claimShape (openingClaimsPinned sys P ζ z0 pins)
  rw [hshape, hR, ← hlds] at hC
  rw [lengths_claimShape, List.map_drop, ← hC]
  rfl

/-! ## A shard of an accepted batch -/

/-- **The layout of the input openings of one shard from the mirror.** For a shard the mirror's
`verifyShardWithFloor` accepts under pinning against a CertiFRI shard proof related to it
(`ShardRel`), under a ranked key related to CertiFRI's, with claimed values at `z₀` related to
CertiFRI's and passing `shardPinsOk`, `shapeOk` and every circuit with a fixed trace active, the
opening proof has the layout of CertiFRI's pinned claims at any points `ζ`, `z0`. -/
theorem proofLayoutOk_of_shard {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (ζ z0 : GoldilocksExt3) :
    proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pinsM).ok = 1
    from hok)
  have hacc : (shardPcsArgs m p input shard z0m pinsM).Accepts := hsa.pcs_accepted.raw_accepted
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hLD : natListLen p.logDegrees = P.logDegrees.size := by
    rw [← natListLen_toList, lrel_eq hP.2.2.2.2.2.1, Array.length_toList]
  refine proofLayoutOk_of_accepts hacc hP.2.2.2.2.2.2.1 (ζ := ζ) (z0 := z0) ?_ ?_
  · show _ = natListLen p.logDegrees :: natListLen p.logDegrees :: natListLen p.logDegrees :: _
    rw [hLD]
    exact lengths_openingClaimsPinned hshape hfixed ζ z0 hpins
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix

/-- **The layout of the input openings of every shard of an accepted batch.** If the mirror's
root verifier accepts the bytes `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing
`Pinned.keyOk` and `pb` to the pinned batch `a`, and shard `i`'s proof passes `shapeOk`, then the
shard's opening proof passes `proofLayoutOk` against the shape of its pinned claims. -/
theorem proofLayoutOk_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true) :
    proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hshs
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  exact proofLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel
    (pins_rel hrelB.2 i) hsh hpins hfa _ _

end WireBridge
