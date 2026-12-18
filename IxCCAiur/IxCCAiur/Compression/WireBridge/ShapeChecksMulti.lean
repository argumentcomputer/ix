import IxCCAiur.Compression.WireBridge.ShapeChecks
import IxCCAiur.Compression.WireBridge.BucketSemantics

/-! # Multi-arity FRI shape checks (`WireBridge.ShapeChecksMulti`)

Generalizes `WireBridge.ShapeChecks` from binary folding with a constant final polynomial to
multi-arity folding (`maxLogArity ∈ {1, 2, 3}`, fold factors `2, 4, 8`) and an arbitrary final
polynomial of length `2 ^ logFinalPolyLen`, matching CertiFRI's `CertiFri.Fri.shapeOkMultiArity`
and `CertiFri.Fri.scheduleOfShape`.

All theorems are parametric in `canonicalScheduleOk = true`, the single schedule check matching
the proof's per-round log-arities against `CertiFri.foldSchedule` on the mirror's distinct
descending log-heights (`collectHeightsDesc`):

1. **Canonical schedule** (`canonicalScheduleOk`, `collectHeightsDesc_eq_distinctLogHeights`,
   `schedule_eq_scheduleOfShape_multi`): reuses `CertiFri.foldSchedule` directly with no duplicate
   schedule definition. Under `ShapeDegrees`, `collectHeightsDesc` equals
   `CertiFri.Fri.distinctLogHeights`, so `canonicalScheduleOk = true` identifies the proof's
   step arities with `CertiFri.Fri.scheduleOfShape` and, for `maxLogArity ∈ {1, 2, 3}`, bounds
   every round log-arity to `{1, 2, 3}` (matching `verifyQueryMulti`).
2. **Final polynomial length** (`finalPolyLenOk`, `constOk_of_pos`, `certiFriConstOk_multi`):
   checks `extGlListLen opening.finalPoly == 2 ^ logFinalPolyLen` (enforced by `pcsFriVerify`).
   CertiFRI's `constOk` (`logFinalPolyLen != 0 || ros.getD rounds 0 == 0`) holds trivially whenever
   `logFinalPolyLen > 0`, and follows from `certiFriConstOk_of_rollRel` when `logFinalPolyLen = 0`.
3. **Tree depth** (`proofLogGmax`, `treeDepthOkMulti`, `logMaxHeight_of_treeDepthOkMulti`):
   checks that the tallest committed matrix has log-height
   `Σ arities + (logBlowup + logFinalPolyLen)`, the depth `pcsFriVerify` passes to
   `mmcsVerifyMulti`.
4. **Minimum heights and query-loop bounds** (`verifyQueryMulti_arities_and_roRest`,
   `allHeightsGeFinal`): because `verifyQueryMulti` accepts only after consuming `roRest` down to
   `.nil` and terminating at `logFinal = logBlowup + logFinalPolyLen`, every opened matrix height
   satisfies `params.logFinalHeight ≤ m.logDegree + params.logBlowup` (the exact field of
   `CertiFri.Fri.shapeOk` and `shapeOkMultiArity`), lands on a round boundary, and (for the first
   bucket `b0`) pins `treeDepthOkMulti` and `logDegrees ≠ .nil` whenever `numQueries > 0`.
5. **Schedule validity and `shapeOkMultiArity`** (`scheduleValid_of_canonicalScheduleOk`,
   `scheduleValid_of_pcsFriVerify`, `stepsMultiOk`, `foldScheduleOkMulti`, `mirrorShapeOkMulti`,
   `pcsFriVerify_shapeMulti`, `friShapeOkMultiArity_of_pcsArgs`): establishes
   `CertiFri.Fri.scheduleValid`, sibling counts `2 ^ a - 1`, and the full
   `CertiFri.Fri.shapeOkMultiArity` predicate for downstream multi-arity PCS bridges.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.P3

/-! ## Distinct descending heights and `CertiFri.foldSchedule` -/

/-- The log-arities extracted from commit-phase steps are the `logArity` fields in order. -/
theorem natListToList_extractStepArities : ∀ steps : CommitPhaseMultiStepList,
    natListToList (extractStepArities steps) = (commitStepListToList steps).map (·.logArity)
  | .nil => rfl
  | .cons st rest => by
    simp only [extractStepArities, natListToList, commitStepListToList, List.map_cons,
      natListToList_extractStepArities rest]

theorem length_extractStepArities (steps : CommitPhaseMultiStepList) :
    (natListToList (extractStepArities steps)).length = commitStepListLen steps := by
  rw [natListToList_extractStepArities, List.length_map, len_commitStepListToList]

private theorem mem_collectHeightsDesc_to_mem : ∀ (lds acc : NatList) (lb x : Nat),
    x ∈ natListToList (collectHeightsDesc lds lb acc) →
      x ∈ natListToList acc ∨ ∃ ld ∈ natListToList lds, x = ld + lb
  | .nil, _, _, _, hx => Or.inl hx
  | .cons ld rest, acc, lb, x, hx => by
    simp only [collectHeightsDesc] at hx
    rcases mem_collectHeightsDesc_to_mem rest _ lb x hx with hx | ⟨ld', hld', rfl⟩
    · rcases mem_insertHeightDesc acc (ld + lb) x hx with rfl | hx
      · exact Or.inr ⟨ld, by simp [natListToList], rfl⟩
      · exact Or.inl hx
    · exact Or.inr ⟨ld', by simp [natListToList, hld'], rfl⟩

/-- `collectHeightsDesc lds lb .nil` contains exactly the log-heights `ld + lb` of `lds`. -/
private theorem mem_collectHeightsDesc_nil_iff (lds : NatList) (lb x : Nat) :
    x ∈ natListToList (collectHeightsDesc lds lb .nil) ↔
      ∃ ld ∈ natListToList lds, x = ld + lb := by
  constructor
  · intro hx
    rcases mem_collectHeightsDesc_to_mem lds .nil lb x hx with h | h
    · cases h
    · exact h
  · rintro ⟨ld, hld, rfl⟩
    exact (mem_collectHeightsDesc lds .nil lb).2 ld hld

/-- Two strictly decreasing lists of naturals with the same elements are equal. -/
private theorem pairwise_gt_eq_of_mem_iff : ∀ {l₁ l₂ : List Nat},
    l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hiff => nomatch (hiff y).mpr List.mem_cons_self
  | x :: _, [], _, _, hiff => nomatch (hiff x).mp List.mem_cons_self
  | x :: xs, y :: ys, h₁, h₂, hiff => by
    rw [List.pairwise_cons] at h₁ h₂
    have hxy : x = y := by
      rcases List.mem_cons.mp ((hiff x).mp List.mem_cons_self) with rfl | hx
      · rfl
      · rcases List.mem_cons.mp ((hiff y).mpr List.mem_cons_self) with rfl | hy
        · rfl
        · have := h₁.1 y hy; have := h₂.1 x hx; omega
    subst hxy
    refine congrArg (x :: ·) (pairwise_gt_eq_of_mem_iff h₁.2 h₂.2 fun z => ?_)
    constructor
    · intro hz
      rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · have := h₁.1 z hz; omega
      · exact hz'
    · intro hz
      rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · have := h₂.1 z hz; omega
      · exact hz'

/-- Under `ShapeDegrees`, the mirror's `collectHeightsDesc` equals CertiFRI's
`Fri.distinctLogHeights`. -/
theorem collectHeightsDesc_eq_distinctLogHeights {logDegrees : NatList} {shape : Fri.ClaimShape}
    (hsh : ShapeDegrees logDegrees shape) (logBlowup : Nat) :
    natListToList (collectHeightsDesc logDegrees logBlowup .nil) =
      Fri.distinctLogHeights logBlowup shape := by
  apply pairwise_gt_eq_of_mem_iff
    (collectHeightsDesc_sorted logDegrees .nil logBlowup List.Pairwise.nil)
    (Fri.distinctLogHeights_pairwise logBlowup shape)
  intro x
  rw [mem_collectHeightsDesc_nil_iff, Fri.mem_distinctLogHeights]
  constructor
  · rintro ⟨ld, hld, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hsh.2 ld hld
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.logDegree, hsh.1 m hm, rfl⟩

/-- The head of `collectHeightsDesc` is the maximum of `heightsAll`. -/
private theorem collectHeightsDesc_head_eq_max {lds : NatList} {lb tallest : Nat} {rest : List Nat}
    (heq : natListToList (collectHeightsDesc lds lb .nil) = tallest :: rest) :
    (natListToList (heightsAll lds lb)).foldr max 0 = tallest := by
  have hp := collectHeightsDesc_sorted lds .nil lb List.Pairwise.nil
  rw [heq, List.pairwise_cons] at hp
  have hmem : tallest ∈ natListToList (heightsAll lds lb) := by
    rw [natListToList_heightsAll]
    obtain ⟨ld, hld, rfl⟩ := (mem_collectHeightsDesc_nil_iff lds lb tallest).mp
      (by rw [heq]; exact List.mem_cons_self)
    exact List.mem_map.mpr ⟨ld, hld, rfl⟩
  refine Nat.le_antisymm (foldr_max_le fun x hx => ?_) (le_foldr_max hmem)
  rw [natListToList_heightsAll] at hx
  obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hx
  have hm := (mem_collectHeightsDesc_nil_iff lds lb (ld + lb)).mpr ⟨ld, hld, rfl⟩
  rw [heq, List.mem_cons] at hm
  rcases hm with h | h
  · exact Nat.le_of_eq h
  · exact Nat.le_of_lt (hp.1 _ h)

/-- `collectHeightsDesc` is nonempty whenever `logDegrees` is nonempty. -/
private theorem collectHeightsDesc_ne_nil {lds : NatList} (hne : lds ≠ .nil) (lb : Nat) :
    natListToList (collectHeightsDesc lds lb .nil) ≠ [] := by
  cases lds with
  | nil => exact absurd rfl hne
  | cons ld tail =>
    intro hnil
    have hm := (mem_collectHeightsDesc_nil_iff (.cons ld tail) lb (ld + lb)).mpr
      ⟨ld, by simp [natListToList], rfl⟩
    rw [hnil] at hm
    cases hm

/-- `shape.flatten` is nonempty whenever `logDegrees` is nonempty under `ShapeDegrees`. -/
theorem shape_flatten_ne_nil_of_logDegrees {logDegrees : NatList} {shape : Fri.ClaimShape}
    (hsh : ShapeDegrees logDegrees shape) (hne : logDegrees ≠ .nil) :
    shape.flatten ≠ [] := by
  cases logDegrees with
  | nil => exact absurd rfl hne
  | cons d _ =>
    obtain ⟨m, hm, -⟩ := hsh.2 d (by simp [natListToList])
    exact List.ne_nil_of_mem hm

/-! ## 1. Canonical schedule -/

/-- Whether `opening`'s commit-phase log-arities equal CertiFRI's canonical Plonky3 /
`multi-stark` schedule `CertiFri.foldSchedule` on the mirror's distinct descending log-heights,
stopping at `logBlowup + logFinalPolyLen` with cap `maxLogArity`. -/
def canonicalScheduleOk (logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) : Bool :=
  natListToList (extractStepArities opening.commitPhaseOpenings) ==
    CertiFri.foldSchedule (natListToList (collectHeightsDesc logDegrees logBlowup .nil))
      (logBlowup + logFinalPolyLen) maxLogArity

theorem canonicalScheduleOk_spec (logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) :
    canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true ↔
      natListToList (extractStepArities opening.commitPhaseOpenings) =
        CertiFri.foldSchedule (natListToList (collectHeightsDesc logDegrees logBlowup .nil))
          (logBlowup + logFinalPolyLen) maxLogArity :=
  beq_iff_eq

/-- Under `canonicalScheduleOk` and `ShapeDegrees`, the proof's log-arities are CertiFRI's
`Fri.scheduleOfShape`. -/
theorem arities_eq_scheduleOfShape {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hc : canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hma : p.maxLogArity = maxLogArity) (hsh : ShapeDegrees logDegrees shape) :
    Fri.scheduleOfShape p shape =
      natListToList (extractStepArities opening.commitPhaseOpenings) := by
  rw [(canonicalScheduleOk_spec _ _ _ _ _).mp hc]
  unfold Fri.scheduleOfShape FriParams.logFinalHeight
  rw [hlb, hfp, hma, collectHeightsDesc_eq_distinctLogHeights hsh logBlowup]

/-- **Multi-arity schedule equality for `maxLogArity ∈ {1, 2, 3}`.** Under `canonicalScheduleOk`,
the proof's log-arities equal `Fri.scheduleOfShape p shape`, and every round folds by
`a ∈ {1, 2, 3}` with `1 ≤ a ≤ maxLogArity`. -/
theorem schedule_eq_scheduleOfShape_multi {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hc : canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true)
    (hma1 : 1 ≤ maxLogArity) (hma3 : maxLogArity ≤ 3)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hma : p.maxLogArity = maxLogArity) (hsh : ShapeDegrees logDegrees shape) :
    Fri.scheduleOfShape p shape =
        natListToList (extractStepArities opening.commitPhaseOpenings) ∧
      ∀ a ∈ natListToList (extractStepArities opening.commitPhaseOpenings),
        1 ≤ a ∧ a ≤ maxLogArity ∧ (a = 1 ∨ a = 2 ∨ a = 3) := by
  refine ⟨arities_eq_scheduleOfShape hc hlb hfp hma hsh, fun a ha => ?_⟩
  rw [(canonicalScheduleOk_spec _ _ _ _ _).mp hc] at ha
  have hp := collectHeightsDesc_sorted logDegrees .nil logBlowup List.Pairwise.nil
  cases hdh : natListToList (collectHeightsDesc logDegrees logBlowup .nil) with
  | nil => rw [hdh, CertiFri.foldSchedule] at ha; cases ha
  | cons tallest rest =>
    rw [hdh] at hp ha
    obtain ⟨h1, h2⟩ := CertiFri.foldSchedule_bounds hp (by omega) a ha
    exact ⟨h1, h2, by omega⟩

/-- The canonical schedule check subsumes the binary shape checks (`maxLogArity = 1`,
`logFinalPolyLen = 0`). -/
theorem canonicalScheduleOk_of_binary {logDegrees : NatList} {logBlowup : Nat}
    {opening : StarkWire.FriProof}
    (hd : treeDepthOk logDegrees logBlowup opening = true)
    (hs : foldScheduleOk 1 opening = true) (hne : logDegrees ≠ .nil) :
    canonicalScheduleOk logDegrees logBlowup 0 1 opening = true := by
  rw [canonicalScheduleOk_spec, arities_of_foldScheduleOk hs]
  have hp := collectHeightsDesc_sorted logDegrees .nil logBlowup List.Pairwise.nil
  cases hdh : natListToList (collectHeightsDesc logDegrees logBlowup .nil) with
  | nil => exact absurd hdh (collectHeightsDesc_ne_nil hne logBlowup)
  | cons tallest rest =>
    rw [hdh] at hp
    rw [CertiFri.foldSchedule_binary hp, Nat.add_zero]
    have hmax := collectHeightsDesc_head_eq_max hdh
    unfold treeDepthOk depthOk at hd
    rw [beq_iff_eq.mp hd] at hmax
    congr 1
    omega

/-- With `1 ≤ maxLogArity` and every matrix height at least `logBlowup + logFinalPolyLen`, the
canonical schedule's arities lie in `[1, maxLogArity]` and sum to the distance from the tallest
matrix to `logBlowup + logFinalPolyLen`. -/
theorem canonicalSchedule_bounds_and_sum {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    (hc : canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true)
    (hma1 : 1 ≤ maxLogArity) (hne : logDegrees ≠ .nil)
    (hge : ∀ ld ∈ natListToList logDegrees, logBlowup + logFinalPolyLen ≤ ld + logBlowup) :
    (∀ a ∈ natListToList (extractStepArities opening.commitPhaseOpenings),
        1 ≤ a ∧ a ≤ maxLogArity) ∧
      (natListToList (extractStepArities opening.commitPhaseOpenings)).sum +
          (logBlowup + logFinalPolyLen) =
        (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 := by
  have heq := (canonicalScheduleOk_spec _ _ _ _ _).mp hc
  have hp := collectHeightsDesc_sorted logDegrees .nil logBlowup List.Pairwise.nil
  cases hdh : natListToList (collectHeightsDesc logDegrees logBlowup .nil) with
  | nil => exact absurd hdh (collectHeightsDesc_ne_nil hne logBlowup)
  | cons tallest rest =>
    rw [hdh] at hp heq
    have hmax := collectHeightsDesc_head_eq_max hdh
    obtain ⟨ld₀, hld₀, htall⟩ := (mem_collectHeightsDesc_nil_iff logDegrees logBlowup tallest).mp
      (by rw [hdh]; exact List.mem_cons_self)
    have htle : logBlowup + logFinalPolyLen ≤ tallest := htall ▸ hge ld₀ hld₀
    rw [heq, hmax]
    refine ⟨CertiFri.foldSchedule_bounds hp (by omega), ?_⟩
    rw [CertiFri.foldSchedule_sum hp (by omega)]
    omega

/-! ## 2. Final polynomial length and `constOk` -/

/-- The final polynomial has `2 ^ logFinalPolyLen` coefficients. -/
def finalPolyLenOk (logFinalPolyLen : Nat) (opening : StarkWire.FriProof) : Bool :=
  extGlListLen opening.finalPoly == 2 ^ logFinalPolyLen

theorem finalPolyLenOk_spec (logFinalPolyLen : Nat) (opening : StarkWire.FriProof) :
    finalPolyLenOk logFinalPolyLen opening = true ↔
      extGlListLen opening.finalPoly = 2 ^ logFinalPolyLen :=
  beq_iff_eq

theorem finalPolyConstOk_iff_finalPolyLenOk (logFinalPolyLen : Nat) (opening : StarkWire.FriProof) :
    finalPolyConstOk logFinalPolyLen opening = true ↔
      logFinalPolyLen = 0 ∧ finalPolyLenOk logFinalPolyLen opening = true := by
  simp only [finalPolyConstOk, finalPolyLenOk, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

theorem finalPolyLenOk_of_pcsFriVerify {a : PcsArgs} (hacc : a.Accepts) :
    finalPolyLenOk a.logFinalPolyLen a.opening = true := by
  rw [finalPolyLenOk_spec, (PcsArgs.accepts_spec hacc).2.2.2.2.2.1, pow2NatExact_eq]

theorem finalPolySize_of_finalPolyLenOk {lfp : Nat} {opening : StarkWire.FriProof}
    {fp : Array GoldilocksExt3} {p : FriParams} (hrel : ExtListRel opening.finalPoly fp)
    (hok : finalPolyLenOk lfp opening = true) (hfp : p.logFinalPolyLen = lfp) :
    fp.size = p.finalPolyLen := by
  rw [← Array.length_toList, ← hrel.length_eq, len_extGlListToList,
    (finalPolyLenOk_spec _ _).mp hok, FriParams.finalPolyLen, hfp]

/-- CertiFRI's `constOk` holds trivially whenever `p.logFinalPolyLen > 0`. -/
theorem constOk_of_pos {p : FriParams} (hp : 0 < p.logFinalPolyLen)
    (ros : Array GoldilocksExt3) (rounds : Nat) :
    (p.logFinalPolyLen != 0 || ros.getD rounds 0 == 0) = true := by
  have hne : p.logFinalPolyLen ≠ 0 := by omega
  simp [hne]

/-- CertiFRI's `constOk` for arbitrary `p.logFinalPolyLen`: trivial when `p.logFinalPolyLen > 0`,
and given by `certiFriConstOk_of_rollRel` when `p.logFinalPolyLen = 0`. -/
theorem certiFriConstOk_multi {p : FriParams} {logBlowup n : Nat} {arities : List Nat}
    {b0 : RollBucket} {roRest : RollBucketList} {ros : Array GoldilocksExt3}
    (hz : ZeroAt logBlowup (.cons b0 roRest)) (hb0 : b0.height = n)
    (h0 : b0.ro = extGlOf (ros.getD 0 0))
    (hrel : RollRel n arities roRest (ros.toList.drop 1))
    (hfin : arities.sum + (logBlowup + p.logFinalPolyLen) = n) :
    (p.logFinalPolyLen != 0 || ros.getD arities.length 0 == 0) = true := by
  by_cases hp0 : p.logFinalPolyLen = 0
  · rw [hp0, Nat.add_zero] at hfin
    exact certiFriConstOk_of_rollRel hp0 hz hb0 h0 hrel hfin
  · exact constOk_of_pos (Nat.pos_of_ne_zero hp0) ros arities.length

/-! ## 3. Tree depth -/

/-- The log-size of the first evaluation domain computed by `pcsFriVerify`:
`Σ arities + (logBlowup + logFinalPolyLen)`. -/
def proofLogGmax (logBlowup logFinalPolyLen : Nat) (opening : StarkWire.FriProof) : Nat :=
  sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen)

/-- The tallest committed matrix has log-height `Σ arities + (logBlowup + logFinalPolyLen)`,
the depth at which `pcsFriVerify` checks the input MMCS openings. -/
def treeDepthOkMulti (logDegrees : NatList) (logBlowup logFinalPolyLen : Nat)
    (opening : StarkWire.FriProof) : Bool :=
  depthOk (heightsAll logDegrees logBlowup) (proofLogGmax logBlowup logFinalPolyLen opening)

theorem treeDepthOkMulti_iff (logDegrees : NatList) (logBlowup logFinalPolyLen : Nat)
    (opening : StarkWire.FriProof) :
    treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true ↔
      (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 =
        (natListToList (extractStepArities opening.commitPhaseOpenings)).sum +
          logBlowup + logFinalPolyLen := by
  unfold treeDepthOkMulti depthOk proofLogGmax
  rw [beq_iff_eq, sumNatList_eq_sum, Nat.add_assoc]

theorem treeDepthOkMulti_spec {logDegrees : NatList} {logBlowup logFinalPolyLen : Nat}
    {opening : StarkWire.FriProof} {dims : List Dimensions}
    (hl : HeightsRel (heightsAll logDegrees logBlowup) dims) :
    treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true ↔
      Merkle.maxLogHeight dims =
        (natListToList (extractStepArities opening.commitPhaseOpenings)).sum +
          logBlowup + logFinalPolyLen := by
  unfold treeDepthOkMulti proofLogGmax
  rw [depthOk_iff hl, sumNatList_eq_sum, Nat.add_assoc]

/-- Under `treeDepthOkMulti`, CertiFRI's `logMaxHeight` equals `proofLogGmax`. -/
theorem logMaxHeight_of_treeDepthOkMulti {logDegrees : NatList}
    {logBlowup logFinalPolyLen : Nat} {opening : StarkWire.FriProof} {shape : Fri.ClaimShape}
    (hs : ShapeDegrees logDegrees shape)
    (hok : treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true) :
    (natListToList (extractStepArities opening.commitPhaseOpenings)).sum +
        logBlowup + logFinalPolyLen =
      Fri.logMaxHeight logBlowup shape := by
  rw [logMaxHeight_eq hs, (treeDepthOkMulti_iff _ _ _ _).mp hok]

/-- `logMaxHeight` in `PcsArgs.logGmax` / `proofLogGmax` form. -/
theorem logMaxHeight_eq_proofLogGmax {logDegrees : NatList}
    {logBlowup logFinalPolyLen : Nat} {opening : StarkWire.FriProof} {shape : Fri.ClaimShape}
    (hs : ShapeDegrees logDegrees shape)
    (hok : treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true) :
    Fri.logMaxHeight logBlowup shape = proofLogGmax logBlowup logFinalPolyLen opening := by
  rw [logMaxHeight_eq hs]
  exact beq_iff_eq.mp hok

theorem treeDepthOkMulti_of_canonicalScheduleOk {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    (hc : canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true)
    (hma1 : 1 ≤ maxLogArity) (hne : logDegrees ≠ .nil)
    (hge : ∀ ld ∈ natListToList logDegrees, logBlowup + logFinalPolyLen ≤ ld + logBlowup) :
    treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true := by
  rw [treeDepthOkMulti_iff, Nat.add_assoc]
  exact (canonicalSchedule_bounds_and_sum hc hma1 hne hge).2.symm

theorem treeDepthOk_of_treeDepthOkMulti {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    (hd : treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true)
    (hf : finalPolyConstOk logFinalPolyLen opening = true)
    (hs : foldScheduleOk maxLogArity opening = true) :
    treeDepthOk logDegrees logBlowup opening = true := by
  unfold treeDepthOk depthOk
  unfold treeDepthOkMulti depthOk proofLogGmax at hd
  rw [logGmax_of_shape hs hf] at hd
  exact hd

/-! ## 4. Minimum heights and `verifyQueryMulti` consuming `roRest` -/

private theorem reconEvals2_len {b0 : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals2 b0 f sibs).ok ≠ 0) : extGlListLen sibs = 1 := by
  rcases sibs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | exact absurd rfl h | rfl

private theorem reconEvals4_len {idx : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals4 idx f sibs).ok ≠ 0) : extGlListLen sibs = 3 := by
  rcases sibs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact absurd rfl h | rfl

private theorem reconEvals8_len {idx : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals8 idx f sibs).ok ≠ 0) : extGlListLen sibs = 7 := by
  rcases sibs with
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact absurd rfl h | rfl

private theorem rollinArity_bounds {folded : ExtGl} {logCur la logFinal : Nat} {beta : ExtGl}
    {laRest : List Nat} {roRest : RollBucketList}
    (hla1 : 1 ≤ la) (hlac : la ≤ logCur) (hfin : logFinal ≤ logCur - la)
    (hrest : ∀ b ∈ rollBucketListToList (rollinArity folded (logCur - la) la beta roRest).rest,
      logFinal ≤ b.height ∧ b.height < logCur - la ∧
        ∃ r, 1 ≤ r ∧ r ≤ laRest.length ∧ b.height + Fri.cumLogArity laRest r = logCur - la) :
    ∀ b ∈ rollBucketListToList roRest,
      logFinal ≤ b.height ∧ b.height < logCur ∧
        ∃ r, 1 ≤ r ∧ r ≤ (la :: laRest).length ∧
          b.height + Fri.cumLogArity (la :: laRest) r = logCur := by
  cases roRest with
  | nil => intro _ hb; cases hb
  | cons b' rest =>
    intro b hb
    unfold rollinArity at hrest
    by_cases he : b'.height = logCur - la
    · simp only [he, beq_self_eq_true, ↓reduceIte] at hrest
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨by omega, by omega, 1, Nat.le_refl 1, by simp,
          by rw [Fri.cumLogArity_cons_succ, Fri.cumLogArity_zero]; omega⟩
      · obtain ⟨h1, h2, r, hr1, hr2, hr3⟩ := hrest b hb
        exact ⟨h1, by omega, r + 1, by omega, by simp; omega,
          by rw [Fri.cumLogArity_cons_succ]; omega⟩
    · have hef : (b'.height == logCur - la) = false := beq_false_of_ne he
      simp only [hef, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨h1, h2, r, hr1, hr2, hr3⟩ := hrest b hb
      exact ⟨h1, by omega, r + 1, by omega, by simp; omega,
        by rw [Fri.cumLogArity_cons_succ]; omega⟩

private theorem not_ite_zero_ne {c : Prop} [Decidable c] {t : VerifyQueryOut}
    (h : (if c then ({ ok := 0, folded := extZero, remBits := .nil, rows := .nil } :
      VerifyQueryOut) else t).ok ≠ 0) : ¬ c ∧ t.ok ≠ 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact absurd rfl h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- **What an accepted `verifyQueryMulti` chain establishes**: every round has log-arity
`a ∈ {1, 2, 3}` with `a ≤ maxLogArity`, the arities sum to `logCur - logFinal`, each sibling row
has length `2 ^ a - 1`, and because `roRest` must be drained to `.nil`, every bucket in `roRest`
has height in `[logFinal, logCur)` and lands on a round boundary. -/
theorem verifyQueryMulti_arities_and_roRest :
    ∀ (openings : ExtGlListList) (folded : ExtGl) (betas : ExtGlList) (arities : NatList)
      (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList)
      (logFinal maxLogArity : Nat),
      (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal
        maxLogArity).ok ≠ 0 →
      (∀ a ∈ natListToList arities, 1 ≤ a ∧ a ≤ maxLogArity ∧ a ≤ 3) ∧
      (natListToList arities).sum + logFinal = logCur ∧
      LRel (fun a s => extGlListLen s = 2 ^ a - 1)
        (natListToList arities) (extGlListListToList openings) ∧
      ∀ b ∈ rollBucketListToList roRest,
        logFinal ≤ b.height ∧ b.height < logCur ∧
          ∃ r, 1 ≤ r ∧ r ≤ (natListToList arities).length ∧
            b.height + Fri.cumLogArity (natListToList arities) r = logCur
  | .nil, _, betas, arities, _, logCur, roRest, logFinal, _, h => by
    cases betas with
    | cons _ _ => exact absurd rfl h
    | nil =>
    cases arities with
    | cons _ _ => exact absurd rfl h
    | nil =>
    cases roRest with
    | cons _ _ => exact absurd rfl h
    | nil =>
      simp only [verifyQueryMulti] at h
      have heq : logCur = logFinal := by
        by_contra hne
        simp [beq_false_of_ne hne] at h
      have hsum : (natListToList .nil).sum + logFinal = logCur := by simp [natListToList, heq]
      exact ⟨(fun _ hm => nomatch hm), hsum, trivial, fun _ hm => nomatch hm⟩
  | .cons sibs opRest, folded, betas, arities, domIdx, logCur, roRest, logFinal, mla, h => by
    cases betas with
    | nil => exact absurd rfl h
    | cons beta betaRest =>
    cases arities with
    | nil => exact absurd rfl h
    | cons la laRest =>
      unfold verifyQueryMulti at h
      dsimp only at h
      obtain ⟨hbad, h⟩ := not_ite_zero_ne h
      have hab : 1 ≤ la ∧ la ≤ mla ∧ la ≤ logCur := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
        omega
      suffices ∃ (f1 : ExtGl) (idRest : BitList), la ≤ 3 ∧ extGlListLen sibs = 2 ^ la - 1 ∧
          (verifyQueryMulti (rollinArity f1 (logCur - la) la beta roRest).folded betaRest opRest
            laRest idRest (logCur - la) (rollinArity f1 (logCur - la) la beta roRest).rest
            logFinal mla).ok ≠ 0 by
        obtain ⟨f1, idRest, hk3, hsl, hrec⟩ := this
        obtain ⟨ihA, ihS, ihL, ihR⟩ := verifyQueryMulti_arities_and_roRest opRest _ betaRest
          laRest idRest (logCur - la) _ logFinal mla hrec
        refine ⟨fun a ha => ?_, ?_, ⟨hsl, ihL⟩,
          rollinArity_bounds (by omega) hab.2.2 (by omega) ihR⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · exact ihA a ha
        · simp only [natListToList, List.sum_cons]; omega
      by_cases h1 : la = 1
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h
        rcases domIdx with _ | ⟨b0, idRest⟩
        · exact absurd rfl h
        · obtain ⟨hev, hrec⟩ := not_ite_zero_ne h
          exact ⟨_, idRest, by omega, reconEvals2_len (by simpa [beq_iff_eq] using hev), hrec⟩
      · rw [ite_eq_right (show ¬ (la == 1) = true by simpa [beq_iff_eq] using h1)] at h
        by_cases h2 : la = 2
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h
          rcases domIdx with _ | ⟨b0, _ | ⟨b1, idRest⟩⟩
          · exact absurd rfl h
          · exact absurd rfl h
          · obtain ⟨hev, hrec⟩ := not_ite_zero_ne h
            exact ⟨_, idRest, by omega, reconEvals4_len (by simpa [beq_iff_eq] using hev), hrec⟩
        · rw [ite_eq_right (show ¬ (la == 2) = true by simpa [beq_iff_eq] using h2)] at h
          by_cases h3 : la = 3
          · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at h
            rcases domIdx with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, idRest⟩⟩⟩
            · exact absurd rfl h
            · exact absurd rfl h
            · exact absurd rfl h
            · obtain ⟨hev, hrec⟩ := not_ite_zero_ne h
              exact ⟨_, idRest, by omega, reconEvals8_len (by simpa [beq_iff_eq] using hev), hrec⟩
          · rw [ite_eq_right (show ¬ (la == 3) = true by simpa [beq_iff_eq] using h3)] at h
            exact absurd rfl h

/-- Every roll-in bucket consumed by an accepted `verifyQueryMulti` lies in `[logFinal, logCur)`. -/
theorem allHeightsGeFinal_of_verifyQueryMulti {folded : ExtGl} {betas : ExtGlList}
    {openings : ExtGlListList} {arities : NatList} {domIdx : BitList} {logCur : Nat}
    {roRest : RollBucketList} {logFinal maxLogArity : Nat}
    (h : (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal
      maxLogArity).ok ≠ 0) :
    ∀ b ∈ rollBucketListToList roRest, logFinal ≤ b.height ∧ b.height < logCur :=
  fun b hb =>
    let ⟨h1, h2, _⟩ := (verifyQueryMulti_arities_and_roRest openings folded betas arities domIdx
      logCur roRest logFinal maxLogArity h).2.2.2 b hb
    ⟨h1, h2⟩

/-- `finalizeBuckets` preserves the bucket height list whenever it accepts. -/
theorem finalizeBuckets_heights (lb : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) :
    ∀ (bs : BucketList) (infos : HeightInfoList) (bits : BitList) (prevH : Nat),
      (finalizeBuckets bs infos bits prevH lb zeta pinning z0).ok ≠ 0 →
      (rollBucketListToList
        (finalizeBuckets bs infos bits prevH lb zeta pinning z0).rollBuckets).map
          RollBucket.height = bucketHeights bs
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons _ _, _, _, h => by simp [finalizeBuckets] at h
  | .cons _ _, .nil, _, _, h => by simp [finalizeBuckets] at h
  | .cons b brest, .cons info irest, bits, prevH, h => by
    unfold finalizeBuckets at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hdiv
      rw [ite_eq_right hdiv]
      have htail : (finalizeBuckets brest irest (bitListDrop (prevH - b.height) bits) b.height
          lb zeta pinning z0).ok ≠ 0 := by
        intro hz; apply h; simp [hz]
      simp only [rollBucketListToList, List.map_cons, bucketHeights, bucketsToList,
        finalizeBuckets_heights lb zeta pinning z0 brest irest _ b.height htail]

/-- An accepted `verifyOneQuery` initialized with `buildInitBuckets (collectHeightsDesc ...)`
finalizes into `b0 :: roRest` whose heights are `collectHeightsDesc`, with `b0.height = logGmax`,
no nonzero reduced opening at `logBlowup`, and an accepted `verifyQueryMulti` chain. -/
theorem verifyOneQuery_rollHeights {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {openWs : ExtGlList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities
      (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0) :
    ∃ (b0 : RollBucket) (roRest : RollBucketList),
      b0.height :: (rollBucketListToList roRest).map RollBucket.height =
        natListToList (collectHeightsDesc logDegrees logBlowup .nil) ∧
      b0.height = logGmax ∧
      ZeroAt logBlowup (.cons b0 roRest) ∧
      (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
        maxLogArity).ok ≠ 0 := by
  obtain ⟨hqb, hfin, b0, roRest, hrb, hb0h, hvq, -⟩ := verifyOneQuery_spec h
  have hnd : (natListToList (collectHeightsDesc logDegrees logBlowup .nil)).Nodup :=
    (collectHeightsDesc_sorted logDegrees .nil logBlowup List.Pairwise.nil).imp fun hg =>
      Nat.ne_of_gt hg
  have hbh := (queryBuckets_spec ((extGlListToList openWs).map toF3) hqb
    (bucketsOk_buildInitBuckets openWs _ hnd)).2
  have hfh := finalizeBuckets_heights logBlowup zeta pinning z0 _ heightInfos idxBits logGmax hfin
  have hz := finalizeBuckets_zeroAt logBlowup zeta pinning z0 _ heightInfos idxBits logGmax hfin
  rw [hrb] at hfh hz
  rw [bucketHeights_buildInitBuckets] at hbh
  exact ⟨b0, roRest, hfh.trans hbh, hb0h, hz, hvq⟩

/-- Heights and schedule-coverage facts derived from a single accepted `verifyOneQuery`. -/
theorem verifyOneQuery_heights_spec {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {openWs : ExtGlList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities
      (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0) :
    logDegrees ≠ .nil ∧
    (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 = logGmax ∧
    (∀ a ∈ natListToList arities, 1 ≤ a ∧ a ≤ maxLogArity ∧ a ≤ 3) ∧
    (natListToList arities).sum + logFinal = logGmax ∧
    ∀ ld ∈ natListToList logDegrees,
      logFinal ≤ ld + logBlowup ∧ ld + logBlowup ≤ logGmax ∧
        ∃ r ≤ (natListToList arities).length,
          ld + logBlowup + Fri.cumLogArity (natListToList arities) r = logGmax := by
  obtain ⟨b0, roRest, hhs, hb0h, -, hvq⟩ := verifyOneQuery_rollHeights h
  obtain ⟨hAb, hAs, -, hRest⟩ := verifyQueryMulti_arities_and_roRest _ _ _ _ _ _ _ _ _ hvq
  have hne : logDegrees ≠ .nil := by
    intro h0; subst h0; simp [collectHeightsDesc, natListToList] at hhs
  have hmax : (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 = logGmax := by
    rw [collectHeightsDesc_head_eq_max hhs.symm, hb0h]
  refine ⟨hne, hmax, hAb, hAs, fun ld hld => ?_⟩
  have hm := (mem_collectHeightsDesc_nil_iff logDegrees logBlowup (ld + logBlowup)).mpr
    ⟨ld, hld, rfl⟩
  rw [← hhs, List.mem_cons] at hm
  rcases hm with h0 | htail
  · exact ⟨by omega, by omega, 0, Nat.zero_le _, by simp [Fri.cumLogArity_zero, h0, hb0h]⟩
  · obtain ⟨b, hb, hbh⟩ := List.mem_map.mp htail
    obtain ⟨h1, h2, r, -, hr2, hr3⟩ := hRest b hb
    exact ⟨by omega, by omega, r, hr2, by omega⟩

private theorem first_query_heights {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries) :
    a.logDegrees ≠ .nil ∧
    (natListToList (heightsAll a.logDegrees a.logBlowup)).foldr max 0 = a.logGmax ∧
    (∀ ar ∈ natListToList (extractStepArities a.opening.commitPhaseOpenings),
      1 ≤ ar ∧ ar ≤ a.maxLogArity ∧ ar ≤ 3) ∧
    (natListToList (extractStepArities a.opening.commitPhaseOpenings)).sum +
        (a.logBlowup + a.logFinalPolyLen) = a.logGmax ∧
    ∀ ld ∈ natListToList a.logDegrees,
      a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup ∧ ld + a.logBlowup ≤ a.logGmax ∧
        ∃ r ≤ (natListToList (extractStepArities a.opening.commitPhaseOpenings)).length,
          ld + a.logBlowup +
            Fri.cumLogArity (natListToList (extractStepArities a.opening.commitPhaseOpenings)) r =
              a.logGmax := by
  obtain ⟨boS1, boS2, boQ, io3, p, -, -, hloop⟩ := accepts_queryLoop hacc
  have hlen : bitListListLen a.indices = a.numQueries := bitListListLen_sampleQueryIndices _ _ _
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
    a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
    a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices boS1.openedValues boS2.openedValues
    boQ.openedValues p (extractStepSibs a.opening.commitPhaseOpenings) hloop 0 (by omega)
  exact verifyOneQuery_heights_spec hq

private def mkPcsArgs (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : PcsArgs :=
  { postZetaInput, stage1, stage2, qOpened, prepOpt, opening, s1c, s2c, qc, prepCommit,
    prepIndices, logDegrees, zeta, logBlowup, logFinalPolyLen, maxLogArity, numQueries,
    commitPowBits, queryPowBits, pinning, z0 }

/-- `logDegrees` is nonempty whenever `pcsFriVerify` accepts with at least one query. -/
theorem logDegrees_ne_nil_of_pcsFriVerify {a : PcsArgs} (hacc : a.Accepts)
    (hnq : 0 < a.numQueries) : a.logDegrees ≠ .nil :=
  (first_query_heights hacc hnq).1

/-- `treeDepthOkMulti` follows automatically from an accepted `pcsFriVerify` run with at least one
query (even without `canonicalScheduleOk`). -/
theorem treeDepthOkMulti_of_pcsFriVerify {a : PcsArgs} (hacc : a.Accepts)
    (hnq : 0 < a.numQueries) :
    treeDepthOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.opening = true :=
  beq_iff_eq.mpr (first_query_heights hacc hnq).2.1

/-- **Every matrix height of an accepted `pcsFriVerify` run is at least
`logBlowup + logFinalPolyLen`**, derived from `verifyQueryMulti` consuming `roRest`. -/
theorem allHeightsGeFinal_args {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries)
    {p : FriParams} {shape : Fri.ClaimShape}
    (hlb : p.logBlowup = a.logBlowup) (hfp : p.logFinalPolyLen = a.logFinalPolyLen)
    (hsh : ShapeDegrees a.logDegrees shape) :
    ∀ m ∈ shape.flatten, p.logFinalHeight ≤ m.logDegree + p.logBlowup := by
  intro m hm
  rw [FriParams.logFinalHeight, hlb, hfp]
  exact ((first_query_heights hacc hnq).2.2.2.2 m.logDegree (hsh.1 m hm)).1

/-- Mirror-level version of `allHeightsGeFinal` on `a.logDegrees`. -/
theorem allHeightsGeFinal_of_pcsArgs {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries) :
    ∀ ld ∈ natListToList a.logDegrees, a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup :=
  fun ld hld => ((first_query_heights hacc hnq).2.2.2.2 ld hld).1

/-- **Every matrix in `shape` satisfies `p.logFinalHeight ≤ m.logDegree + p.logBlowup`**
(the exact condition in `CertiFri.Fri.shapeOk` and `CertiFri.Fri.shapeOkMultiArity`), derived from
`verifyQueryMulti` consuming `roRest` on an accepted `pcsFriVerify` run with `numQueries > 0`. -/
theorem allHeightsGeFinal {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl} {p : FriParams} {shape : Fri.ClaimShape}
    (hok : pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1)
    (hnq : 0 < numQueries)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hsh : ShapeDegrees logDegrees shape) :
    ∀ m ∈ shape.flatten, p.logFinalHeight ≤ m.logDegree + p.logBlowup :=
  allHeightsGeFinal_args
    (a := mkPcsArgs postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
      prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0) hok hnq hlb hfp hsh

/-! ## 5. `CertiFri.Fri.scheduleValid` -/

/-- Unfolds `CertiFri.Fri.scheduleValid` into its three `Prop` conjuncts: per-round bounds
`1 ≤ a ≤ p.maxLogArity`, total reduction `arities.sum + p.logFinalHeight = logMaxHeight`, and
every matrix height landing on a round boundary. -/
theorem scheduleValid_iff (p : FriParams) (shape : Fri.ClaimShape) (arities : List Nat) :
    Fri.scheduleValid p shape arities = true ↔
      (∀ a ∈ arities, 1 ≤ a ∧ a ≤ p.maxLogArity) ∧
      arities.sum + p.logFinalHeight = Fri.logMaxHeight p.logBlowup shape ∧
      ∀ m ∈ shape.flatten, ∃ r ≤ arities.length,
        m.logDegree + p.logBlowup + Fri.cumLogArity arities r =
          Fri.logMaxHeight p.logBlowup shape := by
  unfold Fri.scheduleValid
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.mem_range, Nat.lt_succ_iff, and_assoc]

/-- `Fri.scheduleValid` from `canonicalScheduleOk` and `allHeightsGeFinal`. -/
theorem scheduleValid_of_canonicalScheduleOk {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hc : canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true)
    (hma1 : 1 ≤ maxLogArity) (hne : logDegrees ≠ .nil)
    (hge : ∀ ld ∈ natListToList logDegrees, logBlowup + logFinalPolyLen ≤ ld + logBlowup)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hma : p.maxLogArity = maxLogArity) (hsh : ShapeDegrees logDegrees shape) :
    Fri.scheduleValid p shape (natListToList (extractStepArities opening.commitPhaseOpenings)) =
      true := by
  rw [← arities_eq_scheduleOfShape hc hlb hfp hma hsh]
  refine Fri.scheduleValid_scheduleOfShape (by omega)
    (shape_flatten_ne_nil_of_logDegrees hsh hne) fun m hm => ?_
  rw [FriParams.logFinalHeight, hlb, hfp]
  exact hge m.logDegree (hsh.1 m hm)

/-- `Fri.scheduleValid` directly from an accepted `pcsFriVerify` run with `numQueries > 0`
(even without `canonicalScheduleOk`, since `verifyQueryMulti` checks every round arity and drains
every bucket in `roRest`). -/
theorem scheduleValid_of_pcsFriVerify {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries)
    {p : FriParams} {shape : Fri.ClaimShape}
    (hlb : p.logBlowup = a.logBlowup) (hfp : p.logFinalPolyLen = a.logFinalPolyLen)
    (hma : p.maxLogArity = a.maxLogArity) (hsh : ShapeDegrees a.logDegrees shape) :
    Fri.scheduleValid p shape (natListToList (extractStepArities a.opening.commitPhaseOpenings)) =
      true := by
  obtain ⟨-, hmax, hAb, hAs, hcov⟩ := first_query_heights hacc hnq
  have hn : Fri.logMaxHeight p.logBlowup shape = a.logGmax := by
    rw [hlb, logMaxHeight_eq hsh, hmax]
  rw [scheduleValid_iff, hn, FriParams.logFinalHeight, hlb, hfp, hma]
  refine ⟨fun ar har => ⟨(hAb ar har).1, (hAb ar har).2.1⟩, hAs, fun m hm => ?_⟩
  exact (hcov m.logDegree (hsh.1 m hm)).2.2

/-- Degree-level form of the `scheduleValid` sum: `arities.sum + p.logFinalPolyLen` equals the
tallest matrix log-degree in a nonempty `shape`. -/
theorem arities_sum_add_logFinalPolyLen {p : FriParams} {shape : Fri.ClaimShape}
    {arities : List Nat} (hv : Fri.scheduleValid p shape arities = true)
    (hne : shape.flatten ≠ []) :
    arities.sum + p.logFinalPolyLen = (shape.flatten.map (·.logDegree)).foldr max 0 := by
  have hsum := ((scheduleValid_iff p shape arities).mp hv).2.1
  rw [FriParams.logFinalHeight, Fri.logMaxHeight] at hsum
  have hshift : ∀ (l : List Nat) (c : Nat), l ≠ [] → (l.map (· + c)).foldr max 0 =
      l.foldr max 0 + c := by
    intro l c hl
    induction l with
    | nil => exact absurd rfl hl
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        rw [List.map_cons, List.foldr_cons, ih (List.cons_ne_nil _ _)]
        simp only [List.foldr_cons]
        omega
  have hmap : shape.flatten.map (fun m => m.logDegree + p.logBlowup) =
      (shape.flatten.map (·.logDegree)).map (· + p.logBlowup) := by
    rw [List.map_map]; rfl
  rw [hmap, hshift _ _ (by simpa using hne)] at hsum
  omega

/-! ## 6. Multi-arity step checks, conjunction, and `shapeOkMultiArity` -/

/-- Every query's sibling row has `2 ^ logArity - 1` elements. -/
def siblingsMultiOk (logArity : Nat) : ExtGlListList → Bool
  | .nil => true
  | .cons s rest => extGlListLen s == 2 ^ logArity - 1 && siblingsMultiOk logArity rest

/-- Every commit-phase step has log-arity in `[1, min maxLogArity 3]` and `2 ^ a - 1` siblings
per query. -/
def stepsMultiOk (maxLogArity : Nat) : CommitPhaseMultiStepList → Bool
  | .nil => true
  | .cons st rest =>
    decide (1 ≤ st.logArity ∧ st.logArity ≤ maxLogArity ∧ st.logArity ≤ 3) &&
      siblingsMultiOk st.logArity st.siblingValues &&
      stepsMultiOk maxLogArity rest

/-- `maxLogArity ∈ {1, 2, 3}`, one commit-phase step per commit round, valid per-step arity and
sibling counts `2 ^ a - 1`, and step arities matching `CertiFri.foldSchedule`. -/
def foldScheduleOkMulti (logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) : Bool :=
  decide (1 ≤ maxLogArity ∧ maxLogArity ≤ 3) &&
    commitStepListLen opening.commitPhaseOpenings == proofNumRounds opening &&
    stepsMultiOk maxLogArity opening.commitPhaseOpenings &&
    canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening

/-- Multi-arity counterpart of `mirrorShapeOk`: row widths, multi-arity tree depth,
`2 ^ logFinalPolyLen` final polynomial length, and the canonical multi-arity fold schedule. -/
def mirrorShapeOkMulti (wS1 wS2 wQ wP logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) : Bool :=
  inputWidthsOk wS1 wS2 wQ wP opening.inputOpenings &&
    treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening &&
    finalPolyLenOk logFinalPolyLen opening &&
    foldScheduleOkMulti logDegrees logBlowup logFinalPolyLen maxLogArity opening

theorem siblingsMultiOk_spec (logArity : Nat) : ∀ sibs : ExtGlListList,
    siblingsMultiOk logArity sibs = true ↔
      ∀ s ∈ extGlListListToList sibs, extGlListLen s = 2 ^ logArity - 1
  | .nil => by simp [siblingsMultiOk, extGlListListToList]
  | .cons s rest => by
    simp only [siblingsMultiOk, Bool.and_eq_true, beq_iff_eq, siblingsMultiOk_spec logArity rest,
      extGlListListToList, List.mem_cons, forall_eq_or_imp]

theorem stepsMultiOk_spec (maxLogArity : Nat) : ∀ steps : CommitPhaseMultiStepList,
    stepsMultiOk maxLogArity steps = true ↔
      ∀ st ∈ commitStepListToList steps,
        (1 ≤ st.logArity ∧ st.logArity ≤ maxLogArity ∧ st.logArity ≤ 3) ∧
          ∀ s ∈ extGlListListToList st.siblingValues, extGlListLen s = 2 ^ st.logArity - 1
  | .nil => by simp [stepsMultiOk, commitStepListToList]
  | .cons st rest => by
    simp only [stepsMultiOk, Bool.and_eq_true, decide_eq_true_eq, siblingsMultiOk_spec,
      stepsMultiOk_spec maxLogArity rest, commitStepListToList, List.mem_cons, forall_eq_or_imp]

theorem foldScheduleOkMulti_spec (logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) :
    foldScheduleOkMulti logDegrees logBlowup logFinalPolyLen maxLogArity opening = true ↔
      (1 ≤ maxLogArity ∧ maxLogArity ≤ 3) ∧
      commitStepListLen opening.commitPhaseOpenings = proofNumRounds opening ∧
      stepsMultiOk maxLogArity opening.commitPhaseOpenings = true ∧
      canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity opening = true := by
  simp only [foldScheduleOkMulti, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem mirrorShapeOkMulti_spec (wS1 wS2 wQ wP logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : StarkWire.FriProof) :
    mirrorShapeOkMulti wS1 wS2 wQ wP logDegrees logBlowup logFinalPolyLen maxLogArity opening =
        true ↔
      inputWidthsOk wS1 wS2 wQ wP opening.inputOpenings = true ∧
      treeDepthOkMulti logDegrees logBlowup logFinalPolyLen opening = true ∧
      finalPolyLenOk logFinalPolyLen opening = true ∧
      foldScheduleOkMulti logDegrees logBlowup logFinalPolyLen maxLogArity opening = true := by
  simp only [mirrorShapeOkMulti, Bool.and_eq_true, and_assoc]

private theorem extGlListListToList_sibsAt_extract (t : Nat) :
    ∀ steps : CommitPhaseMultiStepList,
      extGlListListToList (sibsAt (extractStepSibs steps) t) =
        (commitStepListToList steps).map fun st => sibAt st.siblingValues t
  | .nil => rfl
  | .cons st rest => by
    simp only [extractStepSibs, sibsAt, extGlListListToList, commitStepListToList, List.map_cons,
      extGlListListToList_sibsAt_extract t rest]

/-- Every commit-phase step of an accepted `pcsFriVerify` run with `numQueries > 0` passes
`stepsMultiOk`. -/
theorem stepsMultiOk_of_pcsFriVerify {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries) :
    stepsMultiOk a.maxLogArity a.opening.commitPhaseOpenings = true := by
  rw [stepsMultiOk_spec]
  have hAb := (first_query_heights hacc hnq).2.2.1
  obtain ⟨-, hcSt⟩ := pcsFriVerify_counts hacc
  obtain ⟨boS1, boS2, boQ, io3, p, -, -, hloop⟩ := accepts_queryLoop hacc
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  intro st hst
  refine ⟨?_, fun s hs => ?_⟩
  · apply hAb st.logArity
    rw [natListToList_extractStepArities]
    exact List.mem_map.mpr ⟨st, hst, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs
    have htq : t < a.numQueries := by
      rw [← hcSt _ hst, ← len_extGlListListToList]; exact ht
    have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
      a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
      a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
      a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices boS1.openedValues boS2.openedValues
      boQ.openedValues p (extractStepSibs a.opening.commitPhaseOpenings) hloop t (by omega)
    obtain ⟨-, -, b0, roRest, -, -, hvq, -⟩ := verifyOneQuery_spec hq
    have hlrel := (verifyQueryMulti_arities_and_roRest _ _ _ _ _ _ _ _ _ hvq).2.2.1
    rw [natListToList_extractStepArities, extGlListListToList_sibsAt_extract] at hlrel
    have hitem := LRel.getElem hlrel i (by simpa using hi) (by simpa using hi)
    simp only [List.getElem_map, sibAt_eq_getD, List.getD_eq_getElem _ _ ht] at hitem
    exact hitem

/-- **All proof-level multi-arity shape checks follow from an accepted `pcsFriVerify` run** once
`numQueries > 0`, `maxLogArity ∈ {1, 2, 3}`, and `canonicalScheduleOk = true`. -/
theorem pcsFriVerify_shapeMulti {a : PcsArgs} (hacc : a.Accepts) (hnq : 0 < a.numQueries)
    (hma1 : 1 ≤ a.maxLogArity) (hma3 : a.maxLogArity ≤ 3)
    (hc : canonicalScheduleOk a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true) :
    treeDepthOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.opening = true ∧
    finalPolyLenOk a.logFinalPolyLen a.opening = true ∧
    foldScheduleOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true ∧
    a.logDegrees ≠ .nil ∧
    ∀ ld ∈ natListToList a.logDegrees, a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup := by
  refine ⟨treeDepthOkMulti_of_pcsFriVerify hacc hnq, finalPolyLenOk_of_pcsFriVerify hacc, ?_,
    logDegrees_ne_nil_of_pcsFriVerify hacc hnq,
    fun ld hld => ((first_query_heights hacc hnq).2.2.2.2 ld hld).1⟩
  rw [foldScheduleOkMulti_spec]
  exact ⟨⟨hma1, hma3⟩, (PcsArgs.accepts_spec hacc).2.2.2.2.2.2,
    stepsMultiOk_of_pcsFriVerify hacc hnq, hc⟩

/-- **`CertiFri.Fri.shapeOkMultiArity` at `Fri.scheduleOfShape` from an accepted `pcsFriVerify`
run**, parametric in `canonicalScheduleOk = true` and `claimsShapeOk = true`. -/
theorem friShapeOkMultiArity_of_pcsArgs {a : PcsArgs} (hacc : a.Accepts)
    (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOk a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true)
    {params : FriParams} {logDegreesArr : Array Nat} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hLD : natListToList a.logDegrees = logDegreesArr.toList)
    (hcl : claimsShapeOk params logDegreesArr claims proof = true) :
    Fri.shapeOkMultiArity (F := Goldilocks) (Fri.scheduleOfShape params (Fri.claimShape claims))
      params (Fri.claimShape claims) (claims.map (·.commitment))
      (Fri.claimPoints claims) (Fri.claimValues claims) proof = true := by
  have hpcs := pcsFriVerify_sound hacc
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerify_counts hacc
  have hstM := (stepsMultiOk_spec _ _).mp (stepsMultiOk_of_pcsFriVerify hacc hnq0)
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, hdeg1⟩, hdeg2⟩ := hcl
  have hsd : ShapeDegrees a.logDegrees (Fri.claimShape claims) := by
    constructor
    · intro x hx
      rw [hLD]
      exact of_decide_eq_true (List.all_eq_true.mp hdeg1 x hx)
    · intro d hd'
      rw [hLD] at hd'
      obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg2 d hd')
      exact ⟨x, hx, beq_iff_eq.mp hxd⟩
  have har : Fri.scheduleOfShape params (Fri.claimShape claims) =
      natListToList (extractStepArities a.opening.commitPhaseOpenings) :=
    arities_eq_scheduleOfShape hc hlb hfp hma hsd
  have hge := allHeightsGeFinal_args hacc hnq0 hlb hfp hsd
  have hsv := scheduleValid_of_pcsFriVerify hacc hnq0 hlb hfp hma hsd
  have htd := treeDepthOkMulti_of_pcsFriVerify hacc hnq0
  have hn : Fri.logMaxHeight params.logBlowup (Fri.claimShape claims) = a.logGmax := by
    rw [hlb]; exact logMaxHeight_eq_proofLogGmax hsd htd
  have hgm33 := (PcsArgs.accepts_spec hacc).2.2.2.2.1
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hF
  have hrLen : (Fri.scheduleOfShape params (Fri.claimShape claims)).length =
      proofNumRounds a.opening := by
    rw [har, length_extractStepArities, hpcs.commitOpen_count]; rfl
  have hcaps : proof.commitPhaseCommits.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : proof.commitPowWitnesses.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq, hpcs.commitPow_count]; rfl
  have hops : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList,
      hpcs.commitOpen_count]; rfl
  have hfin : proof.finalPoly.size = params.finalPolyLen :=
    finalPolySize_of_finalPolyLenOk hFfin (finalPolyLenOk_of_pcsFriVerify hacc) hfp
  unfold Fri.shapeOkMultiArity
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
  · rw [bne_iff_ne, hnq]; omega
  · rw [bne_iff_ne, hma]; omega
  · rw [List.all_eq_true]
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.all_eq_true.mp hnp x hx, hge x hx⟩
  · exact decide_eq_true (by omega)
  · rw [har]; exact hsv
  · rw [beq_iff_eq]; simp [Fri.claimShape]
  · rw [beq_iff_eq, hcaps, hrLen]
  · rw [beq_iff_eq, hwit, hrLen]
  · rw [beq_iff_eq, hops, hrLen]
  · rw [List.all_eq_true]
    intro i hi
    have hiR : i < proofNumRounds a.opening := hrLen ▸ List.mem_range.mp hi
    have hiP : i < proof.commitPhaseOpenings.size := hops.symm ▸ hiR
    have hiM : i < (commitStepListToList a.opening.commitPhaseOpenings).length := by
      rw [hFsteps.length_eq, Array.length_toList]; exact hiP
    rw [Array.getElem?_eq_getElem hiP]
    dsimp only
    let st := (commitStepListToList a.opening.commitPhaseOpenings)[i]
    have hstMem : st ∈ commitStepListToList a.opening.commitPhaseOpenings := List.getElem_mem hiM
    have hsr : StepRel st proof.commitPhaseOpenings[i] :=
      LRel.getElem hFsteps i hiM (by simpa using hiP)
    have haI : (Fri.scheduleOfShape params (Fri.claimShape claims)).getD i 1 = st.logArity := by
      rw [har, natListToList_extractStepArities,
        List.getD_eq_getElem _ _ (by simpa using hiM), List.getElem_map]
    obtain ⟨hlaR, hsibR, -⟩ := hsr
    simp only [Bool.and_eq_true, beq_iff_eq, haI]
    refine ⟨⟨hlaR.symm, ?_⟩, ?_⟩
    · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hstMem, hnq]
    · rw [Array.all_eq_true]
      intro j hj
      obtain ⟨sib, hsibMem, hsibRel⟩ := pcs_lrel_mem hsibR (Array.getElem_mem_toList hj)
      rw [beq_iff_eq, ← Array.length_toList, ← hsibRel.length_eq, len_extGlListToList,
        (hstM st hstMem).2 sib hsibMem]
  · rw [List.all_eq_true]
    intro b hb
    have hb' := List.all_eq_true.mp hrows b hb
    cases hob : proof.inputOpenings[b]? with
    | none => rw [hob] at hb'; cases hb'
    | some o =>
      rw [hob] at hb'
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, hb'⟩
      obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob))
      rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]

/-! ## Concrete checks -/

/-- One 8-ary step with one query's seven siblings. -/
def octonaryStep : CommitPhaseMultiStep :=
  { logArity := 3, siblingValues := .cons (extZeros 7) .nil, openingProof := .nil }

private def compactStepsSingle : CommitPhaseMultiStepList :=
  .cons octonaryStep (.cons octonaryStep (.cons quaternaryStep .nil))

private def compactStepsMixed : CommitPhaseMultiStepList :=
  .cons octonaryStep (.cons binaryStep (.cons octonaryStep (.cons binaryStep .nil)))

private theorem extGlListLen_extZeros : ∀ k : Nat, extGlListLen (extZeros k) = k
  | 0 => rfl
  | k + 1 => by simp only [extZeros, extGlListLen, extGlListLen_extZeros k]; omega

example : canonicalScheduleOk (.cons 10 .nil) 4 8 1
    (shapeProof 2 (.cons binaryStep (.cons binaryStep .nil)) (extZeros 1)) = true := by decide

example : canonicalScheduleOk (.cons 16 .nil) 4 8 3
    (shapeProof 3 compactStepsSingle (extZeros 1)) = true := by decide

example : canonicalScheduleOk (.cons 12 (.cons 16 (.cons 12 .nil))) 4 8 3
    (shapeProof 4 compactStepsMixed (extZeros 1)) = true := by decide

example : canonicalScheduleOk (.cons 16 .nil) 4 8 2
    (shapeProof 4 (.cons quaternaryStep (.cons quaternaryStep
      (.cons quaternaryStep (.cons quaternaryStep .nil)))) (extZeros 1)) = true := by decide

example : canonicalScheduleOk (.cons 16 .nil) 4 8 3
    (shapeProof 4 (.cons quaternaryStep (.cons quaternaryStep
      (.cons quaternaryStep (.cons quaternaryStep .nil)))) (extZeros 1)) = false := by decide

example : foldScheduleOkMulti (.cons 16 .nil) 4 8 3
    (shapeProof 3 compactStepsSingle (extZeros 1)) = true := by decide

example : treeDepthOkMulti (.cons 16 .nil) 4 8
    (shapeProof 3 compactStepsSingle (extZeros 1)) = true := by decide

example : treeDepthOkMulti (.cons 15 .nil) 4 8
    (shapeProof 3 compactStepsSingle (extZeros 1)) = false := by decide

example : finalPolyLenOk 8 (shapeProof 3 compactStepsSingle (extZeros 256)) = true := by
  simp [finalPolyLenOk, shapeProof, extGlListLen_extZeros]

example : finalPolyLenOk 8 (shapeProof 3 compactStepsSingle (extZeros 1)) = false := by decide

end WireBridge
