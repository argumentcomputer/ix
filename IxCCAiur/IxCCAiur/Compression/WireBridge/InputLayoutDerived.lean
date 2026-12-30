import IxCCAiur.Compression.WireBridge.MirrorClosed
import IxCCAiur.Compression.WireBridge.KeyCircuits

/-! # The input layout from the mirror (`WireBridge.InputLayoutDerived`)

`pcsInputAgree_of_checks` (`WireBridge.PcsInput`) takes the runnable check `inputLayoutOk` on the
mirror's PCS arguments, CertiFRI's pinned claims and CertiFRI's opening proof. Every conjunct of
it follows from the mirror's acceptance of the shard, the key relation, and runnable checks that
do not mention the input layout:

* `inputLayoutOk_of_shard`: from an accepted `verifyShardWithFloor` under pinning, `ShardRel`, a
  non-empty fixed round, `shapeOk`, `shardPinsOk`, `FixedActive`, `shardMirrorShapeOk`,
  `proofLayoutOk` and `pcsBufferOk`;
* `inputLayoutOk_of_root`: the same at shard `i` of a batch the root verifier accepts under a key
  passing `Pinned.keyOk`, where the fixed round, `shardPinsOk`, `FixedActive`, the key relation
  and the degree bound come from the acceptance and the key check, leaving the conjuncts
  `shapeOk`, `shardMirrorShapeOk`, `proofLayoutOk` and `pcsBufferOk` of
  `StrictKeyed.shardRestB`.

The row-size bound `8 · Σ widths ≤ 1024 · 2 ^ 64` holds because the opened rows of a batch have
the claimed widths of its matrices, every claimed value is absorbed as `24` bytes into the
transcript, and `pcsBufferOk` bounds the transcript by `1024 · 2 ^ 64` bytes.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Lists -/

theorem natListToList_heightsPrep (lb : Nat) : ∀ (lds : NatList) (pis : OptIdxList),
    natListToList (heightsPrep lds lb pis) = (natListToList (prepLds lds pis)).map (· + lb)
  | .nil, _ => by simp [heightsPrep, prepLds, natListToList]
  | .cons _ _, .nil => by simp [heightsPrep, prepLds, natListToList]
  | .cons _ lds, .cons .noIdx pis => by
    simp only [heightsPrep, prepLds]
    exact natListToList_heightsPrep lb lds pis
  | .cons _ lds, .cons (.someIdx _) pis => by
    simp only [heightsPrep, prepLds, natListToList, List.map_cons,
      natListToList_heightsPrep lb lds pis]

theorem heightsMax_eq_foldr : ∀ l : NatList, heightsMax l = (natListToList l).foldr max 0
  | .nil => rfl
  | .cons h rest => by
    simp only [heightsMax, max2Nat, natListToList, List.foldr_cons, heightsMax_eq_foldr rest]
    split <;> omega

theorem maxLogHeight_eq_foldr : ∀ dims : List Dimensions,
    Merkle.maxLogHeight dims = (dims.map (·.logHeight)).foldr max 0
  | [] => rfl
  | d :: ds => by
    simp only [Merkle.maxLogHeight, List.map_cons, List.foldr_cons, maxLogHeight_eq_foldr ds]

theorem LRel.exists_of_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {y : β}, y ∈ bs → ∃ x ∈ as, R x y
  | [], [], _, _, h => nomatch h
  | x :: _, _ :: _, ⟨h1, h2⟩, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, h1⟩
    · obtain ⟨x', hx', hr⟩ := LRel.exists_of_mem_right h2 hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hr⟩

theorem map_zipIdx_snd {α β : Type} (l : List α) (g : Nat → β) :
    l.zipIdx.map (fun p => g p.2) = (List.range l.length).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem map_zipIdx_fst {α β : Type} (l : List α) (g : α → β) :
    l.zipIdx.map (fun p => g p.1) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem range_map_getD (A : Array Nat) (lb : Nat) :
    (List.range A.size).map (fun i => A.getD i 0 + lb) = A.toList.map (· + lb) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < A.size := by simpa using h1
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

/-! ## Rows and widths -/

/-- Rows related word by word to rows of the widths of `dims` meet `Merkle.widthsMatch`. -/
theorem widthsMatch_of_words2Rel {q : U64ListList} {rows : Array (Array Goldilocks)}
    {dims : List Dimensions} (hq : Words2Rel q rows) (hs : RowsShape (dims.map (·.width)) q) :
    Merkle.widthsMatch dims rows.toList = true := by
  unfold Words2Rel at hq
  generalize rows.toList = rs at hq
  induction dims generalizing q rs with
  | nil =>
    cases q with
    | nil => cases rs with
      | nil => rfl
      | cons _ _ => exact hq.elim
    | cons _ _ => exact hs.elim
  | cons d ds ih =>
    cases q with
    | nil => exact hs.elim
    | cons r rr =>
      cases rs with
      | nil => exact hq.elim
      | cons a as =>
        obtain ⟨hw, hs'⟩ := hs
        simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq]
        refine ⟨?_, ih hs' _ hq.2⟩
        rw [← Array.length_toList, ← hq.1.length_eq, length_u64ListToList]
        exact hw

theorem sum_sizes_of_widthsMatch {T : Type} : ∀ (dims : List Dimensions) (rs : List (Array T)),
    Merkle.widthsMatch dims rs = true → (rs.map Array.size).sum = (dims.map (·.width)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Merkle.widthsMatch] at h
  | _ :: _, [], h => by simp [Merkle.widthsMatch] at h
  | d :: ds, r :: rs, h => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.sum_cons, h.1, sum_sizes_of_widthsMatch ds rs h.2]

theorem LRel.getElem?_some_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {i : Nat} {y : β}, bs[i]? = some y →
      ∃ x, as[i]? = some x ∧ R x y
  | [], [], _, _, _, h => by simp at h
  | x :: _, _ :: _, ⟨h1, _⟩, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨x, rfl, h1⟩
  | _ :: _, _ :: _, ⟨_, h2⟩, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact LRel.getElem?_some_right h2 h

/-- Every opened row of a CertiFRI batch related to a mirror batch whose rows have the widths
`w` meets `Merkle.widthsMatch` against matrices of those widths. -/
theorem widthsMatch_of_openingWidths {bo : BatchMultiOpening}
    {o : BatchOpening Goldilocks (PrunedPaths Digest)} {w : NatList} {dims : List Dimensions}
    (hrel : OpeningRel bo o) (hw : OpeningWidths bo w) (hd : natListToList w = dims.map (·.width)) :
    ∀ r ∈ o.openedValues, Merkle.widthsMatch dims r.toList = true := by
  intro r hr
  obtain ⟨q, hq, hqr⟩ := LRel.exists_of_mem_right hrel.1 (Array.mem_toList_iff.mpr hr)
  exact widthsMatch_of_words2Rel hqr (hd ▸ hw q hq)

/-! ## The claimed values bound the widths -/

theorem length_le_flatMap {α β : Type} (F : α → List β) :
    ∀ {l : List α} {x : α}, x ∈ l → (F x).length ≤ (l.flatMap F).length
  | [], _, h => nomatch h
  | y :: l, x, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_flatMap F h
      omega

theorem length_flatMap_eq {α β : Type} (F : α → List β) :
    ∀ l : List α, (l.flatMap F).length = (l.map fun x => (F x).length).sum
  | [] => rfl
  | y :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_eq F l, List.map_cons,
      List.sum_cons]

theorem sum_map_le_sum_map {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | y :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h y List.mem_cons_self
    have h2 := sum_map_le_sum_map f g l fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem claimedWidth_le (mo : MatrixOpening GoldilocksExt3) :
    claimedWidth mo ≤ (mo.points.toList.flatMap (·.values.toList)).length := by
  unfold claimedWidth
  split
  · rename_i pt hpt
    have hmem : pt ∈ mo.points.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hpt
    have := length_le_flatMap (fun q : PointOpening GoldilocksExt3 => q.values.toList) hmem
    simpa using this
  · exact Nat.zero_le _

/-- The widths a claim gives its matrices sum to at most the number of claimed values. -/
theorem sum_claimedWidth_le {claims : PcsClaims} {c : CommitmentOpening GoldilocksExt3 Digest}
    (hc : c ∈ claims.toList) :
    (c.matrices.toList.map claimedWidth).sum ≤ (claimValues claims).size := by
  unfold claimValues
  rw [List.size_toArray]
  refine Nat.le_trans ?_ (length_le_flatMap (fun c : CommitmentOpening GoldilocksExt3 Digest =>
    c.matrices.toList.flatMap fun m => m.points.toList.flatMap (·.values.toList)) hc)
  rw [length_flatMap_eq]
  exact sum_map_le_sum_map _ _ _ fun mo _ => claimedWidth_le mo

theorem observeAll_ext_size (s : Cryptix.CertiFRI.P3.ChallengerState) : ∀ l : List GoldilocksExt3,
    (challenger3V6Batch.observeAll s (l.map Observation.ext)).input.size =
      s.input.size + 24 * l.length
  | [] => by simp [Challenger.observeAll]
  | e :: l => by
    have h1 : (challenger3V6Batch.observe s (.ext e)).input.size = s.input.size + 24 := by
      show (s.observe3 (.ext e)).input.size = _
      rw [observe3_eq, observeBytes_size, obs3Bytes_size]
      rfl
    have ih := observeAll_ext_size (challenger3V6Batch.observe s (.ext e)) l
    simp only [Challenger.observeAll, List.map_cons, List.foldl_cons] at ih ⊢
    rw [ih, h1, List.length_cons]
    omega

/-- Under `pcsBufferOk`, the widths a claim gives its matrices, eight bytes each, stay within
BLAKE3's counter range: every claimed value takes `24` bytes of the transcript. -/
theorem widths_bound_of_pcsBufferOk {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hbuf : pcsBufferOk s params claims proof = true)
    {c : CommitmentOpening GoldilocksExt3 Digest} (hc : c ∈ claims.toList) :
    8 * (c.matrices.toList.map claimedWidth).sum ≤ 1024 * 2 ^ 64 := by
  unfold pcsBufferOk at hbuf
  rw [decide_eq_true_eq, observeAll_ext_size, Array.length_toList] at hbuf
  have := sum_claimedWidth_le hc
  omega

/-! ## One batch -/

theorem claimShape_getD {claims : PcsClaims} {b : Nat}
    {c : CommitmentOpening GoldilocksExt3 Digest} (h : claims[b]? = some c) :
    (claimShape claims).getD b [] = c.matrices.toList.map fun m =>
      (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) := by
  simp [claimShape, List.getD_eq_getElem?_getD, h]

theorem batchDims_widths_claim {claims : PcsClaims} {b : Nat}
    {c : CommitmentOpening GoldilocksExt3 Digest} (h : claims[b]? = some c) (lb : Nat) :
    (batchDims lb ((claimShape claims).getD b [])).toList.map (·.width) =
      c.matrices.toList.map claimedWidth := by
  rw [claimShape_getD h]
  simp [batchDims]

/-- **`batchLayoutOk` from its parts**: the cap, a matrix, the heights, the depth those heights
give, and the widths of the mirror's rows of the batch, against which the CertiFRI rows are
related; the row-size bound follows from `pcsBufferOk`. -/
theorem batchLayoutOk_of {a : PcsArgs} {params : FriParams} {claims : PcsClaims} {b : Nat}
    {c : CommitmentOpening GoldilocksExt3 Digest}
    {o : BatchOpening Goldilocks (PrunedPaths Digest)} (hc : claims[b]? = some c)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {proof : PcsProof}
    (hbuf : pcsBufferOk s params claims proof = true)
    (hcap : batchCap a b = .cons (digestBytesOf c.commitment) .nil)
    (hne : (batchDims params.logBlowup ((claimShape claims).getD b [])).size ≠ 0)
    (hh : (batchDims params.logBlowup ((claimShape claims).getD b [])).toList.map (·.logHeight) =
      natListToList (batchHeights a b))
    (hdepth : (natListToList (batchHeights a b)).foldr max 0 = batchDepth a b)
    {bo : BatchMultiOpening} {w : NatList} (hrel : OpeningRel bo o) (hw : OpeningWidths bo w)
    (hwd : natListToList w =
      (batchDims params.logBlowup ((claimShape claims).getD b [])).toList.map (·.width)) :
    batchLayoutOk a params (claimShape claims) b c o = true := by
  simp only [batchLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem]
  refine ⟨⟨⟨⟨hcap, hne⟩, hh⟩, by rw [maxLogHeight_eq_foldr, hh, hdepth]⟩, fun r hr => ?_⟩
  have hm := widthsMatch_of_openingWidths hrel hw hwd r hr
  refine ⟨hm, ?_⟩
  rw [sum_sizes_of_widthsMatch _ _ hm, batchDims_widths_claim hc]
  exact widths_bound_of_pcsBufferOk hbuf (List.mem_of_getElem? (by simpa using hc))

/-! ## The key's widths of the active circuits -/

theorem keyMainWidths_eq : ∀ cs : SysCircuitList,
    natListToList (keyMainWidths cs) = (sysCircuitListToList cs).map (·.mainWidth)
  | .nil => rfl
  | .cons _ cs => by
    simp only [keyMainWidths, natListToList, sysCircuitListToList, List.map_cons,
      keyMainWidths_eq cs]

theorem keyStage2Widths_eq : ∀ cs : SysCircuitList,
    natListToList (keyStage2Widths cs) = (sysCircuitListToList cs).map (·.stage2Width)
  | .nil => rfl
  | .cons _ cs => by
    simp only [keyStage2Widths, natListToList, sysCircuitListToList, List.map_cons,
      keyStage2Widths_eq cs]

theorem keyQuotientWidths_eq : ∀ cs : SysCircuitList,
    natListToList (keyQuotientWidths cs) = (sysCircuitListToList cs).map fun c =>
      quotientDegreeOf c.maxDegree + quotientDegreeOf c.maxDegree + quotientDegreeOf c.maxDegree
  | .nil => rfl
  | .cons _ cs => by
    simp only [keyQuotientWidths, natListToList, sysCircuitListToList, List.map_cons,
      keyQuotientWidths_eq cs]

theorem keyPrepWidths_eq : ∀ (cs : SysCircuitList) (pis : OptIdxList),
    natListToList (keyPrepWidths cs pis) = (fixedSel cs pis).filterMap id
  | .nil, pis => by cases pis <;> rfl
  | .cons _ _, .nil => rfl
  | .cons _ cs, .cons .noIdx pis => by
    simp only [keyPrepWidths, fixedSel, List.filterMap_cons, id]
    exact keyPrepWidths_eq cs pis
  | .cons _ cs, .cons (.someIdx _) pis => by
    simp only [keyPrepWidths, fixedSel, List.filterMap_cons, id, natListToList,
      keyPrepWidths_eq cs pis]

/-- **A numeric field of the selected circuits** is the field of the key's circuits at the active
positions. -/
theorem selectActiveCircuits_map (f : StarkWire.SysCircuit → Nat) :
    ∀ (ms : SysCircuitList) (ma : NatList) (bs : List Bool),
      LRel BitRel (natListToList ma) bs → (selectActiveCircuits ms ma).ok = 1 →
      (sysCircuitListToList (selectActiveCircuits ms ma).circuits).map f =
        (activeList bs).map fun ci => ((sysCircuitListToList ms).map f).getD ci 0
  | .nil, ma, bs, hb, hsc => by
    cases ma with
    | cons _ _ => simp [selectActiveCircuits] at hsc
    | nil =>
      cases bs with
      | cons _ _ => exact absurd hb id
      | nil => simp [selectActiveCircuits, sysCircuitListToList, activeList]
  | .cons c cs, ma, bs, hb, hsc => by
    cases ma with
    | nil => simp [selectActiveCircuits] at hsc
    | cons b arest =>
    cases bs with
    | nil => exact absurd hb id
    | cons bb bs =>
    obtain ⟨hbb, hbs⟩ := hb
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      simp only [selectActiveCircuits, beq_self_eq_true, ↓reduceIte] at hsc ⊢
      split at hsc
      · cases hsc
      rename_i hph
      rw [ite_eq_right hph, selectActiveCircuits_map f cs arest bs hbs hsc]
      simp only [activeList, Bool.false_eq_true, ↓reduceIte, List.map_map, sysCircuitListToList,
        List.map_cons]
      rfl
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      simp only [selectActiveCircuits, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsc ⊢
      simp only [sysCircuitListToList, List.map_cons, activeList, ↓reduceIte,
        selectActiveCircuits_map f cs arest bs hbs hsc, List.map_map, List.getD_cons_zero]
      rfl

theorem circ_getD_of_lrel {f : StarkWire.SysCircuit → Nat} {g : KeyCircuit → Nat} :
    ∀ {ms : List StarkWire.SysCircuit} {ks : List KeyCircuit}, LRel CircuitRel ms ks →
      (∀ x y, y ∈ ks → CircuitRel x y → f x = g y) →
      ∀ ci, ci < ks.length → (ms.map f).getD ci 0 = g (ks.getD ci default)
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | x :: _, y :: _, ⟨h1, _⟩, hfg, 0, _ => by
    simp [hfg x y List.mem_cons_self h1]
  | _ :: _, _ :: _, ⟨_, h2⟩, hfg, ci + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact circ_getD_of_lrel h2 (fun a b hb => hfg a b (List.mem_cons_of_mem _ hb)) ci
      (by simpa using h)

theorem lt_of_mem_activeIndices {active : Array Bool} {ci : Nat}
    (h : ci ∈ activeIndices active) : ci < active.size := by
  unfold activeIndices at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

/-- **The widths of the active circuits, mirror and CertiFRI**: a field of the selected circuits
of the mirror's key is the corresponding field of CertiFRI's circuits at the active indices. -/
theorem selected_map_eq {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {ma : NatList} {active : Array Bool} (hb : LRel BitRel (natListToList ma) active.toList)
    (hsize : active.size = sys.circuits.size)
    (hsc : (selectActiveCircuits m.circuits ma).ok = 1)
    (f : StarkWire.SysCircuit → Nat) (g : Circuit Goldilocks → Nat)
    (hfg : ∀ x y, y ∈ k.circuits.toList → CircuitRel x y → f x = g y.toCircuit) :
    (sysCircuitListToList (selectActiveCircuits m.circuits ma).circuits).map f =
      (activeIndices active).map fun ci => g (sys.circuits.getD ci default) := by
  rw [selectActiveCircuits_map f _ _ _ hb hsc, ← activeIndices_eq_activeList]
  have hcs := (pinnedSystem_spec hs).1
  refine List.map_congr_left fun ci hci => ?_
  have hci' : ci < k.circuits.size := by
    have := lt_of_mem_activeIndices hci
    rw [hsize, hcs, Array.size_map] at this
    exact this
  rw [circ_getD_of_lrel (g := fun y => g y.toCircuit) hrel.2.1 hfg ci (by simpa using hci'), hcs,
    circuits_getD_map hci', array_getD_toList]

/-! ## CertiFRI's shape of the pinned claims -/

section Shapes

open Cryptix.CertiFRI.Exec.Stark

theorem batchDims_traceShapes (lb : Nat) (act : List Nat) (lds : Array Nat) (w : Nat → Nat)
    (n : Nat) :
    (batchDims lb (traceShapes act lds w n)).toList =
      act.zipIdx.map fun p => (⟨w p.1, lds.getD p.2 0 + lb⟩ : Dimensions) := by
  simp [batchDims, traceShapes, List.map_map, Function.comp_def]

theorem traceShapes_heights (lb : Nat) (act : List Nat) (lds : Array Nat) (w : Nat → Nat)
    (n : Nat) (h : lds.size = act.length) :
    (batchDims lb (traceShapes act lds w n)).toList.map (·.logHeight) =
      lds.toList.map (· + lb) := by
  rw [batchDims_traceShapes, List.map_map, ← range_map_getD lds lb, h,
    ← map_zipIdx_snd act (fun i => lds.getD i 0 + lb)]
  rfl

theorem traceShapes_widths (lb : Nat) (act : List Nat) (lds : Array Nat) (w : Nat → Nat)
    (n : Nat) : (batchDims lb (traceShapes act lds w n)).toList.map (·.width) = act.map w := by
  rw [batchDims_traceShapes, List.map_map, ← map_zipIdx_fst act w]
  rfl

theorem traceShapes_size (lb : Nat) (act : List Nat) (lds : Array Nat) (w : Nat → Nat)
    (n : Nat) : (batchDims lb (traceShapes act lds w n)).size = act.length := by
  simp [batchDims, traceShapes]

theorem batchDims_widths (lb : Nat) (ms : List MatrixShape) :
    (batchDims lb ms).toList.map (·.width) = ms.map (·.width) := by
  simp [batchDims]

theorem batchDims_heights (lb : Nat) (ms : List MatrixShape) :
    (batchDims lb ms).toList.map (·.logHeight) = ms.map (·.logDegree + lb) := by
  simp [batchDims]

theorem starkShapePinned_getD0 (sys : System Goldilocks Digest) (d : Nat) (active : Array Bool)
    (lds : Array Nat) :
    (starkShapePinned sys d active lds).getD 0 [] = traceShapes (activeIndices active) lds
      (fun ci => (sys.circuits.getD ci default).mainWidth) 3 := by
  unfold starkShapePinned
  cases sys.preprocessedCommit <;> rfl

theorem starkShapePinned_getD1 (sys : System Goldilocks Digest) (d : Nat) (active : Array Bool)
    (lds : Array Nat) :
    (starkShapePinned sys d active lds).getD 1 [] = traceShapes (activeIndices active) lds
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2 := by
  unfold starkShapePinned
  cases sys.preprocessedCommit <;> rfl

theorem starkShapePinned_getD2 (sys : System Goldilocks Digest) (d : Nat) (active : Array Bool)
    (lds : Array Nat) :
    (starkShapePinned sys d active lds).getD 2 [] = traceShapes (activeIndices active) lds
      (fun ci => (sys.circuits.getD ci default).quotientDegree * d) 1 := by
  unfold starkShapePinned
  cases sys.preprocessedCommit <;> rfl

theorem starkShapePinned_getD3 (sys : System Goldilocks Digest) (d : Nat) (active : Array Bool)
    (lds : Array Nat) {dg : Digest} (h : sys.preprocessedCommit = some dg) :
    (starkShapePinned sys d active lds).getD 3 [] =
      fixedShapesPinned sys (activeIndices active) lds := by
  unfold starkShapePinned
  rw [h]
  rfl

/-- The widths of CertiFRI's fixed matrices are the fixed widths of the circuits with a fixed
trace, in circuit order. -/
theorem fixedShapesPinned_widths (sys : System Goldilocks Digest) (act : List Nat)
    (lds : Array Nat) :
    (fixedShapesPinned sys act lds).map (·.width) =
      (List.range sys.circuits.size).filterMap (certSel sys) := by
  unfold fixedShapesPinned
  rw [List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun ci => ?_)
  unfold certSel
  cases h : sys.preprocessedIndices.getD ci none with
  | none => simp
  | some _ => cases act.idxOf? ci <;> simp

/-- With every circuit that has a fixed trace active, the fixed widths in circuit order are those
of the active circuits. -/
theorem certSel_range_eq_active (sys : System Goldilocks Digest) {active : Array Bool}
    (hsize : active.size = sys.circuits.size) (hfa : FixedActive sys active) :
    (List.range sys.circuits.size).filterMap (certSel sys) =
      (activeIndices active).filterMap (certSel sys) := by
  rw [← hsize]
  refine range_filterMap_act active (certSel sys) fun ci hci hoff => ?_
  unfold certSel
  cases h : sys.preprocessedIndices.getD ci none with
  | none => rfl
  | some _ =>
    have := hfa ci (hsize ▸ hci) (by rw [h]; rfl)
    rw [hoff] at this
    cases this

end Shapes

theorem prepLds_mem : ∀ (lds : NatList) (pis : OptIdxList) (x : Nat),
    x ∈ natListToList (prepLds lds pis) → x ∈ natListToList lds
  | .nil, _, _, h => by simp [prepLds, natListToList] at h
  | .cons _ _, .nil, _, h => by simp [prepLds, natListToList] at h
  | .cons _ lds, .cons .noIdx pis, x, h => by
    simp only [prepLds] at h
    exact List.mem_cons_of_mem _ (prepLds_mem lds pis x h)
  | .cons _ lds, .cons (.someIdx _) pis, x, h => by
    simp only [prepLds, natListToList, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (prepLds_mem lds pis x h)

theorem appendPinRows_round_ne {r : OpenedRound} {pins : ExtGlListList} (hr : r ≠ .nil)
    (h : (appendPinRows r pins).ok = 1) : openedRoundToList (appendPinRows r pins).round ≠ [] := by
  cases r with
  | nil => exact absurd rfl hr
  | cons mat rest =>
    unfold appendPinRows at h ⊢
    split at h
    · simp [openedRoundToList]
    · simp at h

theorem batchDims_size (lb : Nat) (ms : List MatrixShape) : (batchDims lb ms).size = ms.length := by
  simp [batchDims]

/-! ## One shard -/

open Cryptix.CertiFRI.Exec.Stark in
/-- **`inputLayoutOk` of one shard.** For a shard the mirror's `verifyShardWithFloor` accepts
under pinning, against a CertiFRI shard proof related to it (`ShardRel`) whose fixed round, if
present, is not empty (`PrepOk`, which the root verifier enforces): under a ranked key related to
CertiFRI's whose circuits have constraint degree at most `33`, the claimed values at `z₀` related
to CertiFRI's `pins`, and the runnable checks `shapeOk`, `shardPinsOk`, every circuit with a fixed
trace active, `shardMirrorShapeOk`, `proofLayoutOk` and `pcsBufferOk`, the runnable check
`inputLayoutOk` passes on the mirror's PCS arguments, CertiFRI's pinned claims at any `ζ`, `z₀` and
CertiFRI's opening proof.

* The number of claims is that of the mirror's batches: three, and one more exactly when the
  shard has a fixed round (`fixedClaimsRel_of_pinned`).
* The first domain is the mirror's `logGmax`: both are the tallest committed height,
  `numRounds + logBlowup` (`treeDepthOk`, `foldScheduleOk`, `finalPolyConstOk`). No fixed matrix
  is taller, since its height is that of an active circuit.
* The commitments are the mirror's caps (`ShardRel`; the fixed one through `SysKeyRel` and the
  single-root key `toPinnedSystem` requires).
* The heights of the three trace batches are the shard's log-degrees plus `logBlowup` in active
  order, the mirror's `heightsAll`; those of the fixed batch are the log-degrees of the active
  circuits with a fixed trace, the mirror's `heightsPrep`. A trace batch has a matrix because the
  claims do; the fixed batch has one because the mirror's fixed round is not empty.
* The widths: the mirror's opened rows have the key's widths of the active matrices
  (`inputWidthsOk`), which are CertiFRI's (the quotient's through `quotientDegreeOf_eq`, at
  degree at most `33`), and CertiFRI's rows are related to the mirror's word by word.
* The row size: a row has the claimed widths of its batch, and every claimed value takes `24`
  bytes of the transcript `pcsBufferOk` bounds. -/
theorem inputLayoutOk_of_shard {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    (hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hprep : PrepOk p.preprocessedOpened)
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (hmshape : shardMirrorShapeOk m p = true)
    (hlay : proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof = true)
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hbuf : pcsBufferOk s sys.fri (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true) :
    inputLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true := by
  have hsa := verifyShard_core_sound hok
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo := hsa.pinned_openings_ok
  rw [hp1] at hpo
  obtain ⟨-, hnone, hsome⟩ := pinnedOpenings_parts hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hcl := claimsShapeOk_of_layoutWith hshape hfixed hpins hfa hlay
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hshapeEq := claimShape_openingClaimsPinnedWith sys P hshape hfixed ζ z0 pins hpins
  have hdeg : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  rw [hdeg] at hshapeEq
  have hms := hmshape
  unfold shardMirrorShapeOk at hms
  obtain ⟨hiw, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hms
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by
    rw [toPinnedSystem_fri hs, hrel.1.1]; rfl
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  obtain ⟨hasz, hldsz, -, -⟩ := shapeOk_facts hshape
  have htl := toList_openingClaimsPinned sys P ζ z0 pins
  have hsize3 : (openingClaimsPinned sys P ζ z0 pins).size =
      3 + ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3).length := by
    have := congrArg List.length htl
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] at this
    omega
  have hAlg : (shardPcsArgs m p input shard z0m pinsM).logGmax =
      proofNumRounds p.openingProof + m.params.logBlowup := logGmax_of_shape hsch hf
  have hAprep : (shardPcsArgs m p input shard z0m pinsM).prepOpt =
      (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt := by
    show (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).prepOpt = _
    rw [hp1]
  -- the first domain
  have hn : logMaxHeight sys.fri.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      (shardPcsArgs m p input shard z0m pinsM).logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd, hAlg]
  have hmax : (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 =
      (shardPcsArgs m p input shard z0m pinsM).logGmax := by
    rw [← logMaxHeight_eq hsd, ← hlb, hn]
  have hall : ∀ x ∈ natListToList p.logDegrees,
      x + m.params.logBlowup ≤ (shardPcsArgs m p input shard z0m pinsM).logGmax := by
    intro x hx
    rw [← hmax, natListToList_heightsAll]
    exact le_foldr_max (List.mem_map_of_mem hx)
  have hprepD : prepDepth (shardPcsArgs m p input shard z0m pinsM) ≤
      (shardPcsArgs m p input shard z0m pinsM).logGmax := by
    show heightsMax (heightsPrep p.logDegrees m.params.logBlowup
      (selectActivePrep m.prepIndices p.active).prepIndices) ≤ _
    rw [heightsMax_eq_foldr, natListToList_heightsPrep]
    refine foldr_max_le fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hall y (prepLds_mem _ _ y hy)
  -- the number of claims
  have hcount : (openingClaimsPinned sys P ζ z0 pins).size =
      3 + prepCount (shardPcsArgs m p input shard z0m pinsM).prepOpt := by
    rw [hsize3, hAprep]
    rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, -, hpp⟩
    · have h3 : (openingClaimsPinned sys P ζ z0 pins).toList.drop 3 = [] := by
        have h := hFix
        rw [hnone hpp] at h
        exact h
      rw [h3, hnone hpp]
      rfl
    · obtain ⟨-, hpo'⟩ := hsome r hpp
      have h := hFix
      rw [hpo'] at h
      obtain ⟨c4, fl, h3, -⟩ := h
      rw [h3, hpo']
      rfl
  have hio : P.openingProof.inputOpenings.size = (openingClaimsPinned sys P ζ z0 pins).size := by
    have h := hlay
    simp only [proofLayoutOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]
    simp [claimShape]
  -- the trace batches have a matrix
  have hne : (activeIndices P.active).length ≠ 0 := by
    have hcl' := hcl
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcl'
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (claimShape (openingClaimsPinned sys P ζ z0 pins)).flatten := by
      cases hh : (claimShape (openingClaimsPinned sys P ζ z0 pins)).flatten with
      | nil => rw [hh] at hfl; simp at hfl
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    have h1 := hsd.1 x hx
    rw [hLD] at h1
    have := List.length_pos_of_mem h1
    rw [Array.length_toList] at this
    omega
  have hF := hP.2.2.2.2.2.2.1
  have hW := (inputWidthsOk_spec _ _ _ _ _).mp hiw
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hcount, hn⟩, hprepD⟩, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, (openingClaimsPinned sys P ζ z0 pins)[b]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hb⟩
  obtain ⟨o, ho⟩ : ∃ o, P.openingProof.inputOpenings[b]? = some o :=
    ⟨_, Array.getElem?_eq_getElem (hio ▸ hb)⟩
  rw [hc, ho]
  show batchLayoutOk _ _ _ b c o = true
  obtain ⟨bo, hbo, hrelo⟩ := LRel.getElem?_some_right hF.2.2.1
    (show P.openingProof.inputOpenings.toList[b]? = some o by rw [Array.getElem?_toList]; exact ho)
  obtain ⟨w, hwb, hwo⟩ : ∃ w,
      [keyMainWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits,
        keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices][b]? = some w ∧
        OpeningWidths bo w := by
    rcases hW with hW | hW
    · obtain ⟨w, hw1, hw2⟩ := LRel.getElem?_some hW hbo
      refine ⟨w, ?_, hw2⟩
      have hb3 : b < 3 := by simpa using (List.getElem?_eq_some_iff.mp hw1).1
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals simpa using hw1
    · exact LRel.getElem?_some hW hbo
  have hcomm : ∀ {j : Nat} {c' : CommitmentOpening GoldilocksExt3 Digest},
      (openingClaimsPinned sys P ζ z0 pins)[j]? = some c' → j < 3 →
      c'.commitment = [P.stage1Commit, P.stage2Commit, P.quotientCommit].getD j default := by
    intro j c' h hj
    rw [← Array.getElem?_toList, htl] at h
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h
      subst h
      rfl
  obtain rfl | rfl | rfl | rfl | h4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  · -- the main trace
    have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.1
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_widths, keyMainWidths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.mainWidth) fun _ _ _ h => h.1
  · -- stage 2
    have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.1
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_widths, keyStage2Widths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.stage2Width)
        fun _ _ _ h => h.2.2.2.2.2.2.2.2.2
  · -- the quotient
    have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.2.1
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_widths, keyQuotientWidths_eq]
      refine selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.quotientDegree * 3)
        fun x y hy h => ?_
      rw [h.2.2.2.1, quotientDegreeOf_eq (hK y hy)]
      show _ = (max y.maxConstraintDegree 2 - 1).nextPowerOfTwo * 3
      omega
  · -- the fixed traces
    rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, hmc, hpp⟩
    · exfalso
      rw [hcount, hAprep, hnone hpp] at hb
      simp [prepCount] at hb
    obtain ⟨happ, hpo'⟩ := hsome r hpp
    have h := hFix
    rw [hpo'] at h
    obtain ⟨c4, fl, h3, hmat, hlds, hround⟩ := h
    obtain ⟨dg, hdg, hcm⟩ : ∃ dg, sys.preprocessedCommit = some dg ∧
        cm = .cons (digestBytesOf dg) .nil := by
      have hcr := hrel.2.2.1
      rw [hmc] at hcr
      rcases (pinnedSystem_spec hs).2 with ⟨hk0, -⟩ | ⟨cap, dg, hk0, hcap, hsys⟩
      · rw [hk0] at hcr; exact hcr.elim
      · rw [hk0] at hcr
        refine ⟨dg, hsys, ?_⟩
        simp only [CommitRel, hcap] at hcr
        cases cm with
        | nil => simp [digestBytesListToList, LRel] at hcr
        | cons x rest =>
          cases rest with
          | cons _ _ => simp [digestBytesListToList, LRel] at hcr
          | nil =>
            simp only [digestBytesListToList, LRel, DigestRel, and_true] at hcr
            rw [hcr]
    have hcc : c = c4 := by
      have h0 : ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3)[0]? = some c := by
        rw [List.getElem?_drop]
        simpa using hc
      rw [h3] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0.symm
    subst hcc
    have hc4 : c.commitment = dg := by
      have h := drop3_openingClaimsPinned P ζ z0 pins hdg
      rw [h3] at h
      simp only [List.cons.injEq, and_true] at h
      rw [h]
    have hfl : fl ≠ [] := by
      intro h0
      rw [h0] at hround
      have hr0 : r ≠ .nil := by
        rintro rfl
        rw [hpp] at hprep
        exact hprep
      have hne' := appendPinRows_round_ne hr0 happ
      cases hh : openedRoundToList (appendPinRows r (splitPins
          (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices pinsM).fixeds).round with
      | nil => exact hne' hh
      | cons _ _ => rw [hh] at hround; exact hround
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · show optCommitCap m.prepCommit = _
      rw [hmc, hc4]
      exact hcm
    · rw [claimShape_getD hc, batchDims_size, List.length_map, hmat,
        List.length_map]
      exact fun h0 => hfl (List.eq_nil_of_length_eq_zero h0)
    · rw [claimShape_getD hc, batchDims_heights, List.map_map, hmat, List.map_map]
      show _ = natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)
      rw [natListToList_heightsPrep, hlds, List.map_map, hlb]
      rfl
    · show (natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)).foldr max 0 =
          heightsMax (heightsPrep p.logDegrees m.params.logBlowup
            (selectActivePrep m.prepIndices p.active).prepIndices)
      exact (heightsMax_eq_foldr _).symm
    · rw [hshapeEq, starkShapePinned_getD3 _ _ _ _ hdg, batchDims_widths, fixedShapesPinned_widths,
        certSel_range_eq_active sys hasz hfa, keyPrepWidths_eq,
        activeSel_eq hrel hchk hs hP.1 hsc hsp, List.filterMap_map]
      rfl
  · exfalso
    have : prepCount (shardPcsArgs m p input shard z0m pinsM).prepOpt ≤ 1 := by
      cases (shardPcsArgs m p input shard z0m pinsM).prepOpt <;> simp [prepCount]
    omega

/-! ## A shard of an accepted batch -/

/-- **`inputLayoutOk` of every shard of an accepted batch.** If the mirror's root verifier accepts
the bytes `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk` and `pb` to
the pinned batch `a`, then for every shard `i` passing the runnable checks `shapeOk`,
`shardMirrorShapeOk`, `proofLayoutOk` and `pcsBufferOk` (all of them conjuncts of
`StrictKeyed.shardRestB`), the runnable check `inputLayoutOk` of `MirrorInputShard` passes. -/
theorem inputLayoutOk_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true)
    (hms : shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true)
    (hlay : proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true)
    (hbuf : pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof = true) :
    inputLayoutOk (mirrorShardArgs (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri (shardClaims k S a i P)
      P.openingProof = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 :=
    fun kc hkc => (keyCircuits_of_keyOk hk hkey kc hkc).2.2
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
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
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
  have hprep : PrepOk p.preprocessedOpened := (hcan.2 p (List.mem_of_getElem? hp)).2.2
  exact inputLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hK hok hPrel hprep
    (pins_rel hrelB.2 i) hsh hpins hfa hms hlay hbuf

end WireBridge
