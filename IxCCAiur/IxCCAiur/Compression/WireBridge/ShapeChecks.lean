import IxCCAiur.Compression.WireBridge.MmcsOpening
import IxCCAiur.Compression.WireBridge.FriFold
import IxCCAiur.Compression.WireBridge.CanonicalSchedule

/-! # Shape checks the deployed verifier makes and the mirror does not (`WireBridge.ShapeChecks`)

`pcsFriVerify` mirrors `Pcs::pcs_fri_verify` generalized to multi-arity folding and an arbitrary
final polynomial; the verifier the compression circuit runs (`MultiStark/Modules/Pcs.lean`,
`StarkVerifier.lean`) folds by two only and ends on a constant. This module states the shape
facts that verifier enforces and the mirror's PCS check does not, as runnable checks on the
mirror's decoded proof and key, each with a specification (`_spec`) and with a counterexample the
mirror's own check would accept and the shape check rejects:

1. **Row widths** (`inputWidthsOk`): every opened row of every input batch has the width of its
   matrix. `Pcs::ro_fold_*` walk an opened row and its opened values in lockstep and need them to
   end together, and `StarkVerifier::ood_loop` pins the opened values' widths to the key; the
   mirror's MMCS check `mmcsVerifyMulti` hashes the rows of one height as a single concatenation,
   so it cannot tell `[[x], [y]]` from `[[x, y], []]` (`leafHashAt_split`). Under the check the
   rows meet CertiFRI's `Merkle.widthsMatch` (`widthsMatch_of_rowWidthsOk`).
2. **Tree depth** (`treeDepthOk`): the tallest committed matrix has log-height
   `numRounds + logBlowup`, the depth the input MMCS openings are checked at (`Pcs.lean`:
   `log_gmax = num_rounds + log_blowup` and the first bucket's height is `log_gmax`). Under the
   check the depth is CertiFRI's `Merkle.maxLogHeight` and `Fri.logMaxHeight`.
3. **Constant final polynomial** (`finalPolyConstOk`): `logFinalPolyLen = 0` and the final
   polynomial has exactly one coefficient (`StarkVerifier::verify_shard`, `Pcs.lean`
   `let &Cons(final_eval, Nil) = final_poly`). With `logFinalPolyLen = 0` CertiFRI's `constOk`
   asks the reduced opening at the final height to be zero; the mirror's
   `finalizeBuckets` rejects a nonzero reduced opening at height `logBlowup`
   (`finalizeBuckets_zeroAt`), which is that height (`certiFriConstOk_of_rollRel`).
4. **Fold schedule** (`foldScheduleOk`): `maxLogArity = 1`, one commit-phase step per round, each
   of log-arity `1` with one sibling per query (`Pcs::verify_commit_multi`,
   `Pcs::verify_query`). Under the check the mirror's schedule is CertiFRI's
   `scheduleOfShape` (`schedule_eq_scheduleOfShape`).

`mirrorShapeOk` is their conjunction; `pcsFriVerify_shape` collects what an accepted mirror run
together with it gives on CertiFRI's side.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## 1. Row widths -/

/-- One opened row per matrix, of the matrix's width `ws`. -/
def rowWidthsOk : NatList → U64ListList → Bool
  | .nil, .nil => true
  | .cons w ws, .cons r rs => u64ListLen r == w && rowWidthsOk ws rs
  | _, _ => false

/-- Every query's opened rows have the widths `ws`. -/
def rowsWidthsOk (ws : NatList) : U64List3 → Bool
  | .nil => true
  | .cons q qs => rowWidthsOk ws q && rowsWidthsOk ws qs

/-- The input openings are the three trace batches (main, stage 2, quotient) and, when present,
the fixed batch, and the rows of each have the widths `wS1`, `wS2`, `wQ`, `wP`. -/
def inputWidthsOk (wS1 wS2 wQ wP : NatList) : BatchMultiOpeningList → Bool
  | .cons s1 (.cons s2 (.cons q .nil)) =>
    rowsWidthsOk wS1 s1.openedValues && rowsWidthsOk wS2 s2.openedValues &&
      rowsWidthsOk wQ q.openedValues
  | .cons s1 (.cons s2 (.cons q (.cons p .nil))) =>
    rowsWidthsOk wS1 s1.openedValues && rowsWidthsOk wS2 s2.openedValues &&
      rowsWidthsOk wQ q.openedValues && rowsWidthsOk wP p.openedValues
  | _ => false

/-- The main-trace widths of the active circuits `cs`. -/
def keyMainWidths : SysCircuitList → NatList
  | .nil => .nil
  | .cons c cs => .cons c.mainWidth (keyMainWidths cs)

/-- The stage-2 widths of the active circuits `cs`. -/
def keyStage2Widths : SysCircuitList → NatList
  | .nil => .nil
  | .cons c cs => .cons c.stage2Width (keyStage2Widths cs)

/-- The quotient widths of the active circuits `cs`: three coordinates for each of the
`quotientDegreeOf maxDegree` quotient chunks. -/
def keyQuotientWidths : SysCircuitList → NatList
  | .nil => .nil
  | .cons c cs =>
    .cons (quotientDegreeOf c.maxDegree + quotientDegreeOf c.maxDegree +
      quotientDegreeOf c.maxDegree) (keyQuotientWidths cs)

/-- The fixed widths of the active circuits `cs` that have a fixed trace. -/
def keyPrepWidths : SysCircuitList → OptIdxList → NatList
  | .cons c cs, .cons pi pis =>
    match pi with
    | .noIdx => keyPrepWidths cs pis
    | .someIdx _ => .cons c.prepWidth (keyPrepWidths cs pis)
  | _, _ => .nil

theorem rowWidthsOk_spec : ∀ (ws : NatList) (q : U64ListList),
    rowWidthsOk ws q = true ↔ RowsShape (natListToList ws) q
  | .nil, .nil => by simp [rowWidthsOk, RowsShape, natListToList]
  | .nil, .cons _ _ => by simp [rowWidthsOk, RowsShape, natListToList]
  | .cons _ _, .nil => by simp [rowWidthsOk, RowsShape, natListToList]
  | .cons w ws, .cons r rs => by
    simp only [rowWidthsOk, Bool.and_eq_true, beq_iff_eq, natListToList, RowsShape,
      rowWidthsOk_spec ws rs]

theorem rowsWidthsOk_spec (ws : NatList) : ∀ rows : U64List3,
    rowsWidthsOk ws rows = true ↔ ∀ q ∈ u64List3ToList rows, RowsShape (natListToList ws) q
  | .nil => by simp [rowsWidthsOk, u64List3ToList]
  | .cons q qs => by
    simp only [rowsWidthsOk, Bool.and_eq_true, rowWidthsOk_spec, rowsWidthsOk_spec ws qs,
      u64List3ToList, List.mem_cons, forall_eq_or_imp]

/-- Every query's rows of the batch `o` have the widths `ws`. -/
def OpeningWidths (o : BatchMultiOpening) (ws : NatList) : Prop :=
  ∀ q ∈ u64List3ToList o.openedValues, RowsShape (natListToList ws) q

theorem inputWidthsOk_spec (wS1 wS2 wQ wP : NatList) (ios : BatchMultiOpeningList) :
    inputWidthsOk wS1 wS2 wQ wP ios = true ↔
      LRel OpeningWidths (batchOpeningListToList ios) [wS1, wS2, wQ] ∨
      LRel OpeningWidths (batchOpeningListToList ios) [wS1, wS2, wQ, wP] := by
  rcases ios with _ | ⟨s1, _ | ⟨s2, _ | ⟨q, _ | ⟨p, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp [inputWidthsOk, batchOpeningListToList, LRel, OpeningWidths, rowsWidthsOk_spec,
      and_assoc]

/-- Rows of the widths of CertiFRI's matrices `dims` meet `Merkle.widthsMatch`. -/
theorem widthsMatch_of_rowsShape {q : U64ListList} {rows : Array (Array Goldilocks)}
    {dims : List Dimensions} (hq : RowsRel q rows) (hs : RowsShape (dims.map (·.width)) q) :
    Merkle.widthsMatch dims rows.toList = true := by
  unfold RowsRel at hq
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

theorem widthsMatch_of_rowWidthsOk {ws : NatList} {q : U64ListList}
    {rows : Array (Array Goldilocks)} {dims : List Dimensions}
    (hdims : natListToList ws = dims.map (·.width)) (hq : RowsRel q rows)
    (hok : rowWidthsOk ws q = true) :
    Merkle.widthsMatch dims rows.toList = true :=
  widthsMatch_of_rowsShape hq (hdims ▸ (rowWidthsOk_spec ws q).mp hok)

/-- The mirror's MMCS check hashes `[[x, y], []]` and `[[x], [y]]` alike
(`leafHashAt_split`); with the widths `(2, 0)` of the first, the second fails the width check. -/
example (x y : U64Bytes) : rowWidthsOk (.cons 2 (.cons 0 .nil)) (rowsSplitB x y) = false := by
  simp [rowWidthsOk, rowsSplitB, u64ListLen]

example (x y : U64Bytes) : rowWidthsOk (.cons 2 (.cons 0 .nil)) (rowsSplitA x y) = true := by
  simp [rowWidthsOk, rowsSplitA, u64ListLen]

/-! ## 2. Tree depth -/

/-- The number of commit-phase rounds of a proof. -/
def proofNumRounds (opening : FriProof) : Nat := merkleCapListLen opening.commitPhaseCommits

/-- The tallest committed matrix has log-height `numRounds + logBlowup`, the depth at which the
input MMCS openings are checked. -/
def treeDepthOk (logDegrees : NatList) (logBlowup : Nat) (opening : FriProof) : Bool :=
  depthOk (heightsAll logDegrees logBlowup) (proofNumRounds opening + logBlowup)

theorem treeDepthOk_spec {logDegrees : NatList} {logBlowup : Nat} {opening : FriProof}
    {dims : List Dimensions} (hl : HeightsRel (heightsAll logDegrees logBlowup) dims) :
    treeDepthOk logDegrees logBlowup opening = true ↔
      Merkle.maxLogHeight dims = proofNumRounds opening + logBlowup :=
  depthOk_iff hl _

theorem natListToList_heightsAll (logBlowup : Nat) : ∀ lds : NatList,
    natListToList (heightsAll lds logBlowup) = (natListToList lds).map (· + logBlowup)
  | .nil => rfl
  | .cons _ rest => by
    simp only [heightsAll, natListToList, List.map_cons, natListToList_heightsAll logBlowup rest]

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], h => nomatch h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem foldr_max_le {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ≤ c) → l.foldr max 0 ≤ c
  | [], _ => Nat.zero_le _
  | y :: ys, h => by
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h y List.mem_cons_self,
      foldr_max_le fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem foldr_max_congr {l₁ l₂ : List Nat} (h₁ : ∀ x ∈ l₁, x ∈ l₂) (h₂ : ∀ x ∈ l₂, x ∈ l₁) :
    l₁.foldr max 0 = l₂.foldr max 0 :=
  Nat.le_antisymm (foldr_max_le fun x hx => le_foldr_max (h₁ x hx))
    (foldr_max_le fun x hx => le_foldr_max (h₂ x hx))

/-- The log-degrees of CertiFRI's claim shape are the mirror's: every matrix of the shape has one
of the mirror's log-degrees, and every one of them is some matrix's. -/
def ShapeDegrees (logDegrees : NatList) (shape : Fri.ClaimShape) : Prop :=
  (∀ m ∈ shape.flatten, m.logDegree ∈ natListToList logDegrees) ∧
    (∀ d ∈ natListToList logDegrees, ∃ m ∈ shape.flatten, m.logDegree = d)

theorem logMaxHeight_eq {logDegrees : NatList} {shape : Fri.ClaimShape}
    (hs : ShapeDegrees logDegrees shape) (logBlowup : Nat) :
    Fri.logMaxHeight logBlowup shape = (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 := by
  unfold Fri.logMaxHeight
  rw [natListToList_heightsAll]
  apply foldr_max_congr
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_, hs.1 m hm, rfl⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, hm, rfl⟩ := hs.2 d hd
    exact List.mem_map.mpr ⟨m, hm, rfl⟩

/-- Under the depth check, CertiFRI's first domain has the mirror's depth. -/
theorem logMaxHeight_of_treeDepthOk {logDegrees : NatList} {logBlowup : Nat}
    {opening : FriProof} {shape : Fri.ClaimShape} (hs : ShapeDegrees logDegrees shape)
    (hok : treeDepthOk logDegrees logBlowup opening = true) :
    Fri.logMaxHeight logBlowup shape = proofNumRounds opening + logBlowup := by
  rw [logMaxHeight_eq hs]
  unfold treeDepthOk depthOk at hok
  exact beq_iff_eq.mp hok

/-! ## 3. Constant final polynomial -/

/-- `logFinalPolyLen = 0` and the final polynomial is one constant. -/
def finalPolyConstOk (logFinalPolyLen : Nat) (opening : FriProof) : Bool :=
  logFinalPolyLen == 0 && extGlListLen opening.finalPoly == 1

theorem extGlListLen_eq_one : ∀ xs : ExtGlList, extGlListLen xs = 1 ↔ ∃ c, xs = .cons c .nil
  | .nil => by simp [extGlListLen]
  | .cons c .nil => by simp [extGlListLen]
  | .cons _ (.cons _ rest) => by simp [extGlListLen]

theorem finalPolyConstOk_spec (logFinalPolyLen : Nat) (opening : FriProof) :
    finalPolyConstOk logFinalPolyLen opening = true ↔
      logFinalPolyLen = 0 ∧ ∃ c, opening.finalPoly = .cons c .nil := by
  simp only [finalPolyConstOk, Bool.and_eq_true, beq_iff_eq, extGlListLen_eq_one]

/-- CertiFRI's `constOk` with `logFinalPolyLen = 0` is the vanishing of the reduced opening at
the final height. -/
theorem constOk_iff {p : FriParams} (hp : p.logFinalPolyLen = 0) (ros : Array GoldilocksExt3)
    (rounds : Nat) :
    (p.logFinalPolyLen != 0 || ros.getD rounds 0 == 0) = true ↔ ros.getD rounds 0 = 0 := by
  simp [hp]

/-! ## 4. Fold schedule -/

/-- One sibling per query. -/
def siblingsBinaryOk : ExtGlListList → Bool
  | .nil => true
  | .cons (.cons _ .nil) rest => siblingsBinaryOk rest
  | .cons _ _ => false

/-- Every step folds by two: log-arity `1` and one sibling per query. -/
def stepsBinaryOk : CommitPhaseMultiStepList → Bool
  | .nil => true
  | .cons st rest => st.logArity == 1 && siblingsBinaryOk st.siblingValues && stepsBinaryOk rest

/-- `maxLogArity = 1` and one binary step per commit round. -/
def foldScheduleOk (maxLogArity : Nat) (opening : FriProof) : Bool :=
  maxLogArity == 1 &&
    commitStepListLen opening.commitPhaseOpenings == proofNumRounds opening &&
    stepsBinaryOk opening.commitPhaseOpenings

theorem siblingsBinaryOk_spec : ∀ sibs : ExtGlListList,
    siblingsBinaryOk sibs = true ↔ ∀ s ∈ extGlListListToList sibs, ∃ e, s = .cons e .nil
  | .nil => by simp [siblingsBinaryOk, extGlListListToList]
  | .cons .nil rest => by simp [siblingsBinaryOk, extGlListListToList]
  | .cons (.cons e .nil) rest => by
    simp [siblingsBinaryOk, extGlListListToList, siblingsBinaryOk_spec rest]
  | .cons (.cons _ (.cons _ _)) rest => by simp [siblingsBinaryOk, extGlListListToList]

theorem stepsBinaryOk_spec : ∀ steps : CommitPhaseMultiStepList,
    stepsBinaryOk steps = true ↔ ∀ st ∈ commitStepListToList steps,
      st.logArity = 1 ∧ ∀ s ∈ extGlListListToList st.siblingValues, ∃ e, s = .cons e .nil
  | .nil => by simp [stepsBinaryOk, commitStepListToList]
  | .cons st rest => by
    simp only [stepsBinaryOk, Bool.and_eq_true, beq_iff_eq, siblingsBinaryOk_spec,
      stepsBinaryOk_spec rest, commitStepListToList, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem foldScheduleOk_spec (maxLogArity : Nat) (opening : FriProof) :
    foldScheduleOk maxLogArity opening = true ↔
      maxLogArity = 1 ∧ commitStepListLen opening.commitPhaseOpenings = proofNumRounds opening ∧
        ∀ st ∈ commitStepListToList opening.commitPhaseOpenings,
          st.logArity = 1 ∧ ∀ s ∈ extGlListListToList st.siblingValues, ∃ e, s = .cons e .nil := by
  simp only [foldScheduleOk, Bool.and_eq_true, beq_iff_eq, stepsBinaryOk_spec, and_assoc]

theorem arities_of_stepsBinaryOk : ∀ steps : CommitPhaseMultiStepList,
    stepsBinaryOk steps = true →
      natListToList (extractStepArities steps) = List.replicate (commitStepListLen steps) 1
  | .nil, _ => rfl
  | .cons st rest, h => by
    simp only [stepsBinaryOk, Bool.and_eq_true, beq_iff_eq] at h
    simp only [extractStepArities, natListToList, commitStepListLen, h.1.1,
      arities_of_stepsBinaryOk rest h.2, Nat.add_comm 1, List.replicate_succ]

theorem sumNatList_eq_sum : ∀ xs : NatList, sumNatList xs = (natListToList xs).sum
  | .nil => rfl
  | .cons x rest => by simp [sumNatList, natListToList, sumNatList_eq_sum rest]

/-- Under the schedule check the proof's arities are `numRounds` ones. -/
theorem arities_of_foldScheduleOk {maxLogArity : Nat} {opening : FriProof}
    (h : foldScheduleOk maxLogArity opening = true) :
    natListToList (extractStepArities opening.commitPhaseOpenings) =
      List.replicate (proofNumRounds opening) 1 := by
  obtain ⟨-, hlen, -⟩ := (foldScheduleOk_spec _ _).mp h
  simp only [foldScheduleOk, Bool.and_eq_true] at h
  rw [arities_of_stepsBinaryOk _ h.2, hlen]

/-- Under the schedule and final-polynomial checks the mirror's `logGmax` is
`numRounds + logBlowup` (`Pcs.lean`: `log_gmax = num_rounds + log_blowup`). -/
theorem logGmax_of_shape {maxLogArity logBlowup logFinalPolyLen : Nat} {opening : FriProof}
    (hs : foldScheduleOk maxLogArity opening = true)
    (hf : finalPolyConstOk logFinalPolyLen opening = true) :
    sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) =
      proofNumRounds opening + logBlowup := by
  rw [sumNatList_eq_sum, arities_of_foldScheduleOk hs, List.sum_replicate, smul_eq_mul,
    Nat.mul_one, ((finalPolyConstOk_spec _ _).mp hf).1, Nat.add_zero]

/-- **The mirror's schedule is CertiFRI's.** Under the shape checks, for CertiFRI parameters with
the key's `logBlowup`, `logFinalPolyLen` and `maxLogArity` and a claim shape with the mirror's
log-degrees, CertiFRI's first domain has log-size `numRounds + logBlowup`, it folds for
`numRounds` rounds, and `scheduleOfShape` is the proof's list of arities. -/
theorem schedule_eq_scheduleOfShape {logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hd : treeDepthOk logDegrees logBlowup opening = true)
    (hf : finalPolyConstOk logFinalPolyLen opening = true)
    (hs : foldScheduleOk maxLogArity opening = true)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hma : p.maxLogArity = maxLogArity)
    (hsh : ShapeDegrees logDegrees shape) (hne : logDegrees ≠ .nil) :
    Fri.logMaxHeight p.logBlowup shape = proofNumRounds opening + logBlowup ∧
      Fri.numRounds p shape = proofNumRounds opening ∧
      Fri.scheduleOfShape p shape = natListToList (extractStepArities opening.commitPhaseOpenings) := by
  have hfp0 : p.logFinalPolyLen = 0 := hfp ▸ ((finalPolyConstOk_spec _ _).mp hf).1
  have hma1 : p.maxLogArity = 1 := hma ▸ ((foldScheduleOk_spec _ _).mp hs).1
  have hn : Fri.logMaxHeight p.logBlowup shape = proofNumRounds opening + logBlowup := by
    rw [hlb]; exact logMaxHeight_of_treeDepthOk hsh hd
  have hR : Fri.numRounds p shape = proofNumRounds opening := by
    unfold Fri.numRounds FriParams.logFinalHeight
    rw [hn, hfp0, hlb]
    omega
  have hflat : shape.flatten ≠ [] := by
    cases logDegrees with
    | nil => exact absurd rfl hne
    | cons d _ =>
      obtain ⟨m, hm, -⟩ := hsh.2 d (by simp [natListToList])
      exact List.ne_nil_of_mem hm
  refine ⟨hn, hR, ?_⟩
  rw [Fri.scheduleOfShape_binary hma1 hflat, hR, arities_of_foldScheduleOk hs]

/-! ### 4b. Multi-arity canonical fold schedule (`D3` §2 / M1) -/

theorem logArityForRoundNat_eq_certiFri (logHeight : Nat) (nextInput : Option Nat)
    (logFinalHeight maxLogArity : Nat) :
    logArityForRoundNat logHeight nextInput logFinalHeight maxLogArity =
      Cryptix.CertiFRI.logArityForRound logHeight nextInput logFinalHeight maxLogArity := rfl

theorem foldScheduleFromNat_eq_certiFri (logFinalHeight maxLogArity : Nat) :
    ∀ (fuel logHeight : Nat) (pending : List Nat),
      foldScheduleFromNat logFinalHeight maxLogArity fuel logHeight pending =
        Cryptix.CertiFRI.foldScheduleFrom logFinalHeight maxLogArity fuel logHeight pending
  | 0, _, _ => rfl
  | fuel + 1, logHeight, pending => by
    unfold foldScheduleFromNat Cryptix.CertiFRI.foldScheduleFrom
    by_cases hdone : logHeight ≤ logFinalHeight
    · simp [hdone]
    · simp only [hdone, ↓reduceIte, logArityForRoundNat_eq_certiFri]
      rw [foldScheduleFromNat_eq_certiFri logFinalHeight maxLogArity fuel]
      rfl

theorem foldScheduleNat_eq_certiFri (inputLogHeights : List Nat)
    (logFinalHeight maxLogArity : Nat) :
    foldScheduleNat inputLogHeights logFinalHeight maxLogArity =
      Cryptix.CertiFRI.foldSchedule inputLogHeights logFinalHeight maxLogArity := by
  cases inputLogHeights with
  | nil => rfl
  | cons tallest rest =>
    exact foldScheduleFromNat_eq_certiFri logFinalHeight maxLogArity
      (tallest - logFinalHeight) tallest rest

private theorem natListToL_eq_natListToList : ∀ xs : NatList,
    natListToL xs = natListToList xs
  | .nil => rfl
  | .cons x rest => by
    simp only [natListToL, natListToList, natListToL_eq_natListToList rest]

theorem collectHeightsDesc_eq_distinctLogHeights {logDegrees : NatList}
    {shape : Fri.ClaimShape} (hsh : ShapeDegrees logDegrees shape) (logBlowup : Nat) :
    natListToList (collectHeightsDesc logDegrees logBlowup .nil) =
      Fri.distinctLogHeights logBlowup shape := by
  rw [← natListToL_eq_natListToList]
  refine eq_of_pairwise_gt_mem_iff (pairwise_gt_collectHeightsDesc_nil logDegrees logBlowup)
    (Fri.distinctLogHeights_pairwise logBlowup shape) fun y => ?_
  rw [mem_collectHeightsDesc_nil, Fri.mem_distinctLogHeights]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [natListToL_eq_natListToList] at hd
    obtain ⟨m, hm, rfl⟩ := hsh.2 d hd
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.logDegree, ?_, rfl⟩
    rw [natListToL_eq_natListToList]
    exact hsh.1 m hm

theorem canonicalScheduleOk_iff (logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (arities : NatList) :
    canonicalScheduleOk logDegrees logBlowup logFinalPolyLen maxLogArity arities = true ↔
      natListToList arities =
        Cryptix.CertiFRI.foldSchedule (natListToList (collectHeightsDesc logDegrees logBlowup .nil))
          (logBlowup + logFinalPolyLen) maxLogArity := by
  unfold canonicalScheduleOk
  rw [beq_iff_eq, natListToL_eq_natListToList, natListToL_eq_natListToList,
    foldScheduleNat_eq_certiFri]

/-- **Multi-arity mirror schedule equals CertiFRI's `scheduleOfShape` (`D3` §2 / M1):**
generalizes `schedule_eq_scheduleOfShape` from binary `maxLogArity = 1, logFinalPolyLen = 0`
to arbitrary `p : FriParams` (including the 4-hop outer multi-arity presets `lb = 4, lfp = 8,
mla = 3`). Under `canonicalScheduleOk` and `ShapeDegrees`, CertiFRI's `scheduleOfShape p shape`
equals the proof's list of round arities identically. -/
theorem schedule_eq_scheduleOfShape_multi {logDegrees : NatList} {opening : FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hc : canonicalScheduleOk logDegrees p.logBlowup p.logFinalPolyLen p.maxLogArity
      (extractStepArities opening.commitPhaseOpenings) = true)
    (hsh : ShapeDegrees logDegrees shape) :
    Fri.scheduleOfShape p shape = natListToList (extractStepArities opening.commitPhaseOpenings) := by
  have heq := (canonicalScheduleOk_iff logDegrees p.logBlowup p.logFinalPolyLen p.maxLogArity
    (extractStepArities opening.commitPhaseOpenings)).mp hc
  rw [collectHeightsDesc_eq_distinctLogHeights hsh p.logBlowup] at heq
  unfold Fri.scheduleOfShape FriParams.logFinalHeight
  exact heq.symm

/-- Corollary of `schedule_eq_scheduleOfShape_multi`: for any non-empty shape and `1 ≤ p.maxLogArity`,
`canonicalScheduleOk` pins the total fold reduction to `logMaxHeight p.logBlowup shape - p.logFinalHeight`
and bounds every round arity to `1 ≤ a ≤ p.maxLogArity`. -/
theorem schedule_eq_scheduleOfShape_multi_bounds {logDegrees : NatList} {opening : FriProof}
    {p : FriParams} {shape : Fri.ClaimShape}
    (hc : canonicalScheduleOk logDegrees p.logBlowup p.logFinalPolyLen p.maxLogArity
      (extractStepArities opening.commitPhaseOpenings) = true)
    (hsh : ShapeDegrees logDegrees shape) (hne : logDegrees ≠ .nil)
    (hmPos : 0 < p.maxLogArity) :
    Fri.scheduleOfShape p shape = natListToList (extractStepArities opening.commitPhaseOpenings) ∧
      sumNatList (extractStepArities opening.commitPhaseOpenings) =
        Fri.logMaxHeight p.logBlowup shape - p.logFinalHeight ∧
      ∀ a ∈ natListToList (extractStepArities opening.commitPhaseOpenings),
        1 ≤ a ∧ a ≤ p.maxLogArity := by
  have hsched := schedule_eq_scheduleOfShape_multi hc hsh
  have hflat : shape.flatten ≠ [] := by
    cases logDegrees with
    | nil => exact absurd rfl hne
    | cons d _ =>
      obtain ⟨m, hm, -⟩ := hsh.2 d (by simp [natListToList])
      exact List.ne_nil_of_mem hm
  have hdh_ne : Fri.distinctLogHeights p.logBlowup shape ≠ [] := by
    intro hemp
    cases hfl : shape.flatten with
    | nil => exact hflat hfl
    | cons m _ =>
      have hmem : m.logDegree + p.logBlowup ∈ Fri.distinctLogHeights p.logBlowup shape :=
        Fri.mem_distinctLogHeights.mpr ⟨m, by simp [hfl], rfl⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
  cases hdh : Fri.distinctLogHeights p.logBlowup shape with
  | nil => exact absurd hdh hdh_ne
  | cons tallest rest =>
    have hpw : (tallest :: rest).Pairwise (· > ·) :=
      hdh ▸ Fri.distinctLogHeights_pairwise p.logBlowup shape
    have htallest : tallest = Fri.logMaxHeight p.logBlowup shape := by
      unfold Fri.logMaxHeight
      rw [List.pairwise_cons] at hpw
      apply Nat.le_antisymm
      · have hmem : tallest ∈ Fri.distinctLogHeights p.logBlowup shape := by
          rw [hdh]; exact List.mem_cons_self
        obtain ⟨m, hm, hm_eq⟩ := Fri.mem_distinctLogHeights.mp hmem
        exact le_foldr_max (List.mem_map.mpr ⟨m, hm, hm_eq⟩)
      · apply foldr_max_le
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
        have hmem : m.logDegree + p.logBlowup ∈ tallest :: rest :=
          hdh ▸ Fri.mem_distinctLogHeights.mpr ⟨m, hm, rfl⟩
        rcases List.mem_cons.mp hmem with h1 | h2
        · omega
        · have := hpw.1 _ h2; omega
    have hsum := Cryptix.CertiFRI.foldSchedule_sum (logFinalHeight := p.logFinalHeight) hpw hmPos
    have hbnd := Cryptix.CertiFRI.foldSchedule_bounds (logFinalHeight := p.logFinalHeight) hpw hmPos
    have hEqSched : natListToList (extractStepArities opening.commitPhaseOpenings) =
        Cryptix.CertiFRI.foldSchedule (tallest :: rest) p.logFinalHeight p.maxLogArity := by
      rw [← hsched]; unfold Fri.scheduleOfShape; rw [hdh]
    refine ⟨hsched, ?_, ?_⟩
    · rw [sumNatList_eq_sum, hEqSched, hsum, htallest]
    · rw [hEqSched]; exact hbnd

/-! ## The conjunction -/

/-- The four shape checks of the deployed verifier on the mirror's PCS inputs: `wS1`, `wS2`,
`wQ`, `wP` are the key's widths of the active matrices (`keyMainWidths`, ...), `logDegrees`
the shard's log-degrees and `logBlowup`, `logFinalPolyLen`, `maxLogArity` the key's
parameters. -/
def mirrorShapeOk (wS1 wS2 wQ wP logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : FriProof) : Bool :=
  inputWidthsOk wS1 wS2 wQ wP opening.inputOpenings &&
    treeDepthOk logDegrees logBlowup opening &&
    finalPolyConstOk logFinalPolyLen opening &&
    foldScheduleOk maxLogArity opening

theorem mirrorShapeOk_spec (wS1 wS2 wQ wP logDegrees : NatList)
    (logBlowup logFinalPolyLen maxLogArity : Nat) (opening : FriProof) :
    mirrorShapeOk wS1 wS2 wQ wP logDegrees logBlowup logFinalPolyLen maxLogArity opening = true ↔
      inputWidthsOk wS1 wS2 wQ wP opening.inputOpenings = true ∧
      treeDepthOk logDegrees logBlowup opening = true ∧
      finalPolyConstOk logFinalPolyLen opening = true ∧
      foldScheduleOk maxLogArity opening = true := by
  simp only [mirrorShapeOk, Bool.and_eq_true, and_assoc]

/-! ## The reduced opening at the final height -/

/-- The roll-in buckets as a list. -/
def rollBucketListToList : RollBucketList → List RollBucket
  | .nil => []
  | .cons b rest => b :: rollBucketListToList rest

/-- Every bucket of height `h` carries a zero reduced opening. -/
def ZeroAt (h : Nat) (rb : RollBucketList) : Prop :=
  ∀ b ∈ rollBucketListToList rb, b.height = h → extIsZero b.ro = 1

theorem cond_of_ite_ne_zero {c : Bool} (h : (if c = true then (1 : Nat) else 0) ≠ 0) :
    c = true := by
  cases c <;> simp_all

/-- `finalizeBuckets` accepts only a zero reduced opening at height `logBlowup`
(`Pcs::finalize_buckets`). -/
theorem finalizeBuckets_zeroAt (logBlowup : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) :
    ∀ (buckets : BucketList) (infos : HeightInfoList) (curBits : BitList) (prevH : Nat),
      (finalizeBuckets buckets infos curBits prevH logBlowup zeta pinning z0).ok ≠ 0 →
      ZeroAt logBlowup
        (finalizeBuckets buckets infos curBits prevH logBlowup zeta pinning z0).rollBuckets
  | .nil, .nil, _, _, _ => by simp [finalizeBuckets, ZeroAt, rollBucketListToList]
  | .nil, .cons _ _, _, _, h => by simp [finalizeBuckets] at h
  | .cons _ _, .nil, _, _, h => by simp [finalizeBuckets] at h
  | .cons b brest, .cons info irest, curBits, prevH, h => by
    have ih := finalizeBuckets_zeroAt logBlowup zeta pinning z0 brest irest
      (bitListDrop (prevH - b.height) curBits) b.height
    revert h
    simp only [finalizeBuckets]
    split
    · intro h; exact absurd rfl h
    · intro h
      have hc := cond_of_ite_ne_zero h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [ZeroAt, rollBucketListToList, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun hb => ?_, ih (by rw [hc.2]; decide)⟩
      simpa [hb] using hc.1

/-- **An accepted query starts on a bucket at `logGmax` with no nonzero reduced opening at
height `logBlowup`**: every query `verifyOneQuery` accepts folds from the reduced opening of a
bucket at height `logGmax`, through the remaining buckets, all with a zero reduced opening at
height `logBlowup`, and its fold chain `verifyQueryMulti` accepts. -/
theorem verifyOneQuery_roll {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0) :
    ∃ (b0 : RollBucket) (roRest : RollBucketList),
      ZeroAt logBlowup (.cons b0 roRest) ∧ b0.height = logGmax ∧
      (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
        maxLogArity).ok ≠ 0 := by
  unfold verifyOneQuery at h
  dsimp only at h
  generalize hb1 : (if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs) = b1 at h
  generalize hb2 : openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h
  generalize hb3 : openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h
  generalize hb4 : openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs
    pinning = b4 at h
  generalize hfin : finalizeBuckets b4.buckets heightInfos idxBits logGmax logBlowup zeta pinning
    z0 = fin at h
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  by_cases c2 : b2.ok = 0
  · simp [c1, c2] at h
  by_cases c3 : b3.ok = 0
  · simp [c1, c2, c3] at h
  by_cases c4 : b4.ok = 0
  · simp [c1, c2, c3, c4] at h
  by_cases c5 : fin.ok = 0
  · simp [c1, c2, c3, c4, c5] at h
  have hz : ZeroAt logBlowup fin.rollBuckets := by
    subst hfin
    exact finalizeBuckets_zeroAt _ _ _ _ _ _ _ _ c5
  rw [ite_eq_right (show ¬ (b1.ok == 0) = true by simpa using c1),
    ite_eq_right (show ¬ (b2.ok == 0) = true by simpa using c2),
    ite_eq_right (show ¬ (b3.ok == 0) = true by simpa using c3),
    ite_eq_right (show ¬ (b4.ok == 0) = true by simpa using c4),
    ite_eq_right (show ¬ (fin.ok == 0) = true by simpa using c5)] at h
  cases hrb : fin.rollBuckets with
  | nil => simp [hrb] at h
  | cons b0 roRest =>
    simp only [hrb] at h
    rw [hrb] at hz
    by_cases c6 : b0.height = logGmax
    · rw [ite_eq_right (show ¬ (b0.height != logGmax) = true by simpa using c6)] at h
      by_cases c7 : (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
          maxLogArity).ok = 0
      · simp [c7] at h
      · exact ⟨b0, roRest, hz, c6, c7⟩
    · simp [c6] at h

/-- Every query of an accepted query loop is accepted by `verifyOneQuery`. -/
theorem queryLoop_queries (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl) :
    ∀ (indices : BitListList) (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound),
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        maxLogArity betas finalPoly pinning z0).ok ≠ 0 →
      ∀ bits ∈ bitListListToList indices,
        ∃ (rS1 rS2 rQ rP : U64ListList) (qSibs : ExtGlListList),
          (verifyOneQuery bits rS1 rS2 rQ rP qSibs arities initBuckets heightInfos colWs stage1
            stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
            maxLogArity betas finalPoly pinning z0).ok ≠ 0
  | .nil, _, _, _, _, _, _ => by simp [bitListListToList]
  | .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, h => by
    cases s1rows with
    | nil => simp [queryLoop] at h
    | cons rS1 s1rest =>
    cases s2rows with
    | nil => simp [queryLoop] at h
    | cons rS2 s2rest =>
    cases qrows with
    | nil => simp [queryLoop] at h
    | cons rQ qrest =>
    cases hpo : prepOpt with
    | noPreprocessed =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]
      have ht : (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
      intro bits hb
      simp only [bitListListToList, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨_, _, _, _, _, hq⟩
      · exact queryLoop_queries arities initBuckets heightInfos colWs stage1 stage2 qOpened
          .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas
          finalPoly pinning z0 irest s1rest s2rest qrest prows _ ht bits hb
    | somePreprocessed round =>
      cases prows with
      | nil => exfalso; apply h; simp [queryLoop, hpo]
      | cons rp rpr =>
        have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]
        have ht : (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
        intro bits hb
        simp only [bitListListToList, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨_, _, _, _, _, hq⟩
        · exact queryLoop_queries arities initBuckets heightInfos colWs stage1 stage2 qOpened
            (.somePreprocessed round) prepIndices logDegrees zeta logBlowup logGmax logFinal
            maxLogArity betas finalPoly pinning z0 irest s1rest s2rest qrest rpr _ ht bits hb

theorem bitListListLen_sampleQueryIndices (logGmax : Nat) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat), bitListListLen (sampleQueryIndices st n logGmax) = n
  | _, 0 => rfl
  | st, n + 1 => by
    simp only [sampleQueryIndices, bitListListLen]
    rw [bitListListLen_sampleQueryIndices logGmax _ n]
    omega

/-- The fold chains of an accepted PCS run: there are `numQueries` query indices and folding
challenges such that every query folds, under the proof's arities, from a bucket at height
`logGmax = Σ arities + logBlowup + logFinalPolyLen` through buckets none of which carries a
nonzero reduced opening at height `logBlowup`, and its fold chain is accepted. -/
theorem pcsFriVerify_queries {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    ∃ (indices : BitListList) (betas : ExtGlList),
      bitListListLen indices = numQueries ∧
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧
          b0.height = sumNatList (extractStepArities opening.commitPhaseOpenings) +
            (logBlowup + logFinalPolyLen) ∧
          (verifyQueryMulti b0.ro betas qSibs (extractStepArities opening.commitPhaseOpenings) bits
            (sumNatList (extractStepArities opening.commitPhaseOpenings) +
              (logBlowup + logFinalPolyLen))
            roRest (logBlowup + logFinalPolyLen) maxLogArity).ok ≠ 0 := by
  unfold pcsFriVerify at hok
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
  generalize hbetaEq : pcsBetas openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits = betaRes at hok
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
  generalize hqpwEq : pcsCheckWitness _ opening.queryPowWitness queryPowBits = qpwRes at hok
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  by_cases hgm : logGmax ≥ 33
  · rw [ite_eq_left hgm] at hok; cases hok
  rw [ite_eq_right hgm] at hok
  by_cases hhf : heightsFit logDegrees logBlowup logGmax = 0
  · simp [hhf] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at hok
  set indices := sampleQueryIndices qpwRes.state numQueries logGmax
  refine ⟨indices, betaRes.vals, bitListListLen_sampleQueryIndices _ _ _, ?_⟩
  have fromLoop : ∀ (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound)
      (initBuckets : BucketList) (heightInfos : HeightInfoList) (colWs : ExtGlList)
      (stage1' stage2' qOpened' : OpenedRound) (prepOpt' : PreprocessedOpt)
      (prepIndices' : OptIdxList) (logDegrees' : NatList) (zeta' : ExtGl) (finalPoly : ExtGlList)
      (pinning' : Nat) (z0' : ExtGl),
      (queryLoop indices s1rows s2rows qrows prows stepSibs
        (extractStepArities opening.commitPhaseOpenings) initBuckets heightInfos colWs
        stage1' stage2' qOpened' prepOpt' prepIndices' logDegrees' zeta' logBlowup logGmax
        (logBlowup + logFinalPolyLen) maxLogArity betaRes.vals finalPoly pinning' z0').ok ≠ 0 →
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧ b0.height = logGmax ∧
          (verifyQueryMulti b0.ro betaRes.vals qSibs (extractStepArities opening.commitPhaseOpenings)
            bits logGmax roRest (logBlowup + logFinalPolyLen) maxLogArity).ok ≠ 0 := by
    intro s1rows s2rows qrows prows stepSibs initBuckets heightInfos colWs stage1' stage2'
      qOpened' prepOpt' prepIndices' logDegrees' zeta' finalPoly pinning' z0' hq bits hb
    obtain ⟨rS1, rS2, rQ, rP, qSibs, hv⟩ :=
      queryLoop_queries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq bits hb
    obtain ⟨b0, roRest, hz, hh, hvq⟩ := verifyOneQuery_roll hv
    exact ⟨qSibs, b0, roRest, hz, hh, hvq⟩
  cases hio : opening.inputOpenings with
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
  set hall := heightsAll logDegrees logBlowup
  by_cases hs1 : mmcsVerifyMulti s1c boS1.openedValues hall indices boS1.openingProof logGmax = 0
  · simp [hs1] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
  by_cases hs2 : mmcsVerifyMulti s2c boS2.openedValues hall indices boS2.openingProof logGmax = 0
  · simp [hs2] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
  by_cases hsq : mmcsVerifyMulti qc boQ.openedValues hall indices boQ.openingProof logGmax = 0
  · simp [hsq] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at hok
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      exact fromLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      by_cases hp0 : mmcsVerifyMulti prepCommit boP.openedValues
          (heightsPrep logDegrees logBlowup prepIndices)
          (dropIndexBits indices (logGmax - heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
          boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 0
      · simp [hp0] at hok
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      exact fromLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0

theorem eq_zero_of_extIsZero {r : GoldilocksExt3} (h : extIsZero (extGlOf r) = 1) : r = 0 := by
  apply eq_of_toModel
  rw [← toF3_extGlOf, (toF3_eq_zero_iff _).mpr h, GoldilocksExt3.toModel_zero]

/-- Under `RollRel`, CertiFRI's reduced opening after the last round is zero when every mirror
bucket at the final height `logCur - Σ as` carries a zero reduced opening: such a bucket carries
CertiFRI's value, and a round without a bucket adds a zero reduced opening. -/
theorem rollRel_last_zero {logFinal : Nat} :
    ∀ (logCur : Nat) (as : List Nat) (rb : RollBucketList) (rs : List GoldilocksExt3),
      RollRel logCur as rb rs → as ≠ [] → logCur - as.sum = logFinal → ZeroAt logFinal rb →
      rs.getD (as.length - 1) 0 = 0
  | _, [], _, _, _, hne, _, _ => absurd rfl hne
  | _, _ :: _, _, [], hrel, _, _, _ => by simp [RollRel] at hrel
  | logCur, [a], rb, r :: rs, hrel, _, hs, hz => by
    simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    cases rb with
    | nil => exact hrel.1
    | cons b rest =>
      rcases hrel with ⟨hh, hro, -⟩ | ⟨-, hr, -⟩
      · apply eq_zero_of_extIsZero
        rw [← hro]
        exact hz b (by simp [rollBucketListToList]) (hh.trans hs)
      · exact hr
  | logCur, a :: a' :: as, rb, r :: rs, hrel, _, hs, hz => by
    have hs' : logCur - a - (a' :: as).sum = logFinal := by
      rw [Nat.sub_sub, ← List.sum_cons]; exact hs
    have hlen : (a :: a' :: as).length - 1 = ((a' :: as).length - 1) + 1 := by simp
    rw [hlen, List.getD_cons_succ]
    cases rb with
    | nil =>
      exact rollRel_last_zero (logCur - a) (a' :: as) .nil rs hrel.2 (by simp) hs'
        (by simp [ZeroAt, rollBucketListToList])
    | cons b rest =>
      rcases hrel with ⟨-, -, hrel⟩ | ⟨-, -, hrel⟩
      · exact rollRel_last_zero (logCur - a) (a' :: as) rest rs hrel (by simp) hs'
          (fun b' hb' => hz b' (by simp [rollBucketListToList, hb']))
      · exact rollRel_last_zero (logCur - a) (a' :: as) (.cons b rest) rs hrel (by simp) hs' hz

theorem array_getD_succ (ros : Array GoldilocksExt3) (k : Nat) :
    ros.getD (k + 1) 0 = (ros.toList.drop 1).getD k 0 := by
  rcases ros with ⟨l⟩
  cases l with
  | nil => simp
  | cons x xs =>
    simp [Array.getD, List.getD_eq_getElem?_getD]
    split <;> simp_all

/-- **CertiFRI's `constOk` from a mirror query.** Take a mirror query that starts on a bucket
`b0` at height `n` and rolls in `roRest`, with no nonzero reduced opening at height `logBlowup`
(`pcsFriVerify_queries`), and CertiFRI reduced openings `ros` that agree with it: the first is
`b0`'s and the others are related to `roRest` by `RollRel`, along a schedule that ends at
`logBlowup`. With `logFinalPolyLen = 0`, CertiFRI's `constOk` holds. -/
theorem certiFriConstOk_of_rollRel {p : FriParams} (hp : p.logFinalPolyLen = 0)
    {logBlowup n : Nat} {arities : List Nat} {b0 : RollBucket} {roRest : RollBucketList}
    {ros : Array GoldilocksExt3}
    (hz : ZeroAt logBlowup (.cons b0 roRest)) (hb0 : b0.height = n)
    (h0 : b0.ro = extGlOf (ros.getD 0 0))
    (hrel : RollRel n arities roRest (ros.toList.drop 1))
    (hfin : arities.sum + logBlowup = n) :
    (p.logFinalPolyLen != 0 || ros.getD arities.length 0 == 0) = true := by
  rw [constOk_iff hp]
  cases arities with
  | nil =>
    simp only [List.sum_nil, Nat.zero_add] at hfin
    apply eq_zero_of_extIsZero
    show extIsZero (extGlOf (ros.getD 0 0)) = 1
    rw [← h0]
    exact hz b0 (by simp [rollBucketListToList]) (hb0.trans hfin.symm)
  | cons a as =>
    have hzr : ZeroAt logBlowup roRest :=
      fun b hb => hz b (by simp [rollBucketListToList, hb])
    have := rollRel_last_zero n (a :: as) roRest _ hrel (by simp) (by omega) hzr
    simpa [array_getD_succ] using this

/-! ## An accepted mirror run under the shape checks -/

/-- **What an accepted mirror run gives under the shape checks.** If `pcsFriVerify` accepts and
`mirrorShapeOk` holds, then:

* every input batch's rows have the key's widths (CertiFRI's `Merkle.widthsMatch` through
  `widthsMatch_of_rowsShape`);
* the proof has `numRounds` binary rounds and the mirror's `logGmax` is `numRounds + logBlowup`,
  the log-height of the tallest committed matrix (CertiFRI's `Merkle.maxLogHeight` through
  `treeDepthOk_spec`, and `scheduleOfShape` through `schedule_eq_scheduleOfShape`);
* `logFinalPolyLen = 0` and the final polynomial is one constant;
* there are `numQueries` queries, each folding from a bucket at height `numRounds + logBlowup`
  down to `logBlowup` with no nonzero reduced opening at height `logBlowup` (CertiFRI's
  `constOk` through `certiFriConstOk_of_rollRel`). -/
theorem pcsFriVerify_shape {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl} {wS1 wS2 wQ wP : NatList}
    (hok : pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1)
    (hshape : mirrorShapeOk wS1 wS2 wQ wP logDegrees logBlowup logFinalPolyLen maxLogArity
      opening = true) :
    (LRel OpeningWidths (batchOpeningListToList opening.inputOpenings) [wS1, wS2, wQ] ∨
      LRel OpeningWidths (batchOpeningListToList opening.inputOpenings) [wS1, wS2, wQ, wP]) ∧
    (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 =
      proofNumRounds opening + logBlowup ∧
    natListToList (extractStepArities opening.commitPhaseOpenings) =
      List.replicate (proofNumRounds opening) 1 ∧
    maxLogArity = 1 ∧
    (logFinalPolyLen = 0 ∧ ∃ c, opening.finalPoly = .cons c .nil) ∧
    ∃ (indices : BitListList) (betas : ExtGlList),
      bitListListLen indices = numQueries ∧
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧
          b0.height = proofNumRounds opening + logBlowup ∧
          (verifyQueryMulti b0.ro betas qSibs (extractStepArities opening.commitPhaseOpenings) bits
            (proofNumRounds opening + logBlowup) roRest logBlowup maxLogArity).ok ≠ 0 := by
  obtain ⟨hw, hd, hf, hs⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hf' := (finalPolyConstOk_spec _ _).mp hf
  have hgm := logGmax_of_shape (logBlowup := logBlowup) hs hf
  obtain ⟨indices, betas, hlen, hq⟩ := pcsFriVerify_queries hok
  refine ⟨(inputWidthsOk_spec _ _ _ _ _).mp hw, ?_, arities_of_foldScheduleOk hs,
    ((foldScheduleOk_spec _ _).mp hs).1, hf', indices, betas, hlen, fun bits hb => ?_⟩
  · unfold treeDepthOk depthOk at hd
    exact beq_iff_eq.mp hd
  · obtain ⟨qSibs, b0, roRest, hz, hh, hv⟩ := hq bits hb
    rw [hgm, hf'.1, Nat.add_zero] at hv
    rw [hgm] at hh
    exact ⟨qSibs, b0, roRest, hz, hh, hv⟩

/-! ## Counterexamples -/

/-- A digest of zero words. -/
def zeroDigest : DigestBytes := { d0 := u64Zero, d1 := u64Zero, d2 := u64Zero, d3 := u64Zero }

/-- A proof with `rounds` commit rounds, the given steps and final polynomial, and no input
openings. -/
def shapeProof (rounds : Nat) (steps : CommitPhaseMultiStepList) (finalPoly : ExtGlList) :
    FriProof :=
  { commitPhaseCommits := (List.replicate rounds ()).foldr
      (fun _ cs => .cons (.cons zeroDigest .nil) cs) .nil
    commitPowWitnesses := .nil
    inputOpenings := .nil
    commitPhaseOpenings := steps
    finalPoly := finalPoly
    queryPowWitness := u64Zero }

/-- One binary step with one query's sibling. -/
def binaryStep : CommitPhaseMultiStep :=
  { logArity := 1, siblingValues := .cons (.cons extZero .nil) .nil, openingProof := .nil }

/-- One 4-ary step with one query's three siblings. -/
def quaternaryStep : CommitPhaseMultiStep :=
  { logArity := 2
    siblingValues := .cons (.cons extZero (.cons extZero (.cons extZero .nil))) .nil
    openingProof := .nil }

/-- Depth: one matrix of log-degree `0` under blowup `1` has height `1`; with one commit round
the input openings are checked at depth `2`, where no matrix lies. -/
example : treeDepthOk (.cons 0 .nil) 1 (shapeProof 1 (.cons binaryStep .nil) (.cons extOne .nil))
    = false := by decide

example : treeDepthOk (.cons 1 .nil) 1 (shapeProof 1 (.cons binaryStep .nil) (.cons extOne .nil))
    = true := by decide

/-- Constant final polynomial: no rounds, a reduced opening `1` and a final polynomial `1`. The
mirror's query loop accepts such a query (`mirrorConstFinalOk_eq`) while CertiFRI's `constOk`
rejects it (`certiFriConstOk_eq`); the mirror reaches it only with `logFinalPolyLen > 0`, and a
final polynomial of `2 ^ logFinalPolyLen` coefficients, which the check rejects. -/
example : finalPolyConstOk 1 (shapeProof 0 .nil (.cons extOne (.cons extZero .nil))) = false := by
  decide

example : finalPolyConstOk 0 (shapeProof 0 .nil (.cons extOne (.cons extZero .nil))) = false := by
  decide

example : finalPolyConstOk 0 (shapeProof 0 .nil (.cons extOne .nil)) = true := by decide

/-- Fold schedule: a 4-ary round under `maxLogArity = 3`, which the mirror's multi-arity loop
admits, and `maxLogArity = 3` itself, are rejected. -/
example : foldScheduleOk 3 (shapeProof 1 (.cons quaternaryStep .nil) (.cons extOne .nil)) = false := by
  decide

example : foldScheduleOk 3 (shapeProof 1 (.cons binaryStep .nil) (.cons extOne .nil)) = false := by
  decide

example : foldScheduleOk 1 (shapeProof 2 (.cons binaryStep .nil) (.cons extOne .nil)) = false := by
  decide

example : foldScheduleOk 1 (shapeProof 1 (.cons binaryStep .nil) (.cons extOne .nil)) = true := by
  decide

/-! ### Multi-arity canonical schedule unit tests & adversarial controls (`D3` §6 M1) -/

/-- Outer preset (`lb = 4, lfp = 8, mla = 3`, `logFinalHeight = 12`), max log-degree `15`
(`tallest = 19`): canonical schedule is `[3, 3, 1]` (sum `7`). Swapped non-canonical
`[1, 3, 3]` (same sum `7`) is rejected. -/
example : canonicalScheduleOk (.cons 15 .nil) 4 8 3 (.cons 3 (.cons 3 (.cons 1 .nil))) = true := by
  decide

example : canonicalScheduleOk (.cons 15 .nil) 4 8 3 (.cons 1 (.cons 3 (.cons 3 .nil))) = false := by
  decide

/-- Multi-height roll-in (`[10, 6]` with `lfh = 2, mla = 3`): canonical schedule is `[3, 1, 3, 1]`. -/
example : canonicalScheduleOk (.cons 8 (.cons 4 .nil)) 2 0 3
    (.cons 3 (.cons 1 (.cons 3 (.cons 1 .nil)))) = true := by
  decide

/-- info: 'WireBridge.schedule_eq_scheduleOfShape_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_eq_scheduleOfShape_multi

/-- info: 'WireBridge.schedule_eq_scheduleOfShape_multi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_eq_scheduleOfShape_multi_bounds

end WireBridge
