import Ix.Cert.Whir.SingleDigestTail

/-! # A bound on direct verifier calls computed from the decoded inputs

Opening points depend on the transcript. Their count, the widths, and
the log degrees do not. Compute those dimensions before running the
challenger and sum the costs across the actual zipped shard sequence.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Direct (TransparentPath HiddenPath)
open Direct.Openings (Claims)
open _root_.MultiStark.V7.PureVerifierV7
open private openingClaimsPinnedZk from MultiStark.Modules.V7.PureVerifierV7

namespace Batch

variable {P : Type}

private def profile (m : MatrixOpening GoldilocksExt5) : MatrixShape :=
  ⟨m.logDegree, claimedWidth m, m.points.size⟩

private theorem profile_open (k : Nat) (x : GoldilocksExt5) (xs : List GoldilocksExt5)
    (rows : Array (Array GoldilocksExt5)) :
    profile (matrixOpening k (x :: xs) rows) =
      ⟨k, (rows.getD 0 #[]).size, min (xs.length + 1) rows.size⟩ := by
  rcases rows with ⟨_ | ⟨y, ys⟩⟩
  · simp [profile, matrixOpening, claimedWidth]
  · simp [profile, matrixOpening, claimedWidth, List.zip, Nat.succ_min_succ]

private theorem shape_map (cs : Claims) :
    claimShape cs = cs.toList.map fun c => c.matrices.toList.map profile := rfl

theorem plain_shape (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath)
    (pins : Array (Array GoldilocksExt5)) (zeta z0 : GoldilocksExt5) :
    claimShape (openingClaimsPinned sys proof zeta z0 pins) =
      claimShape (openingClaimsPinned sys proof 0 0 pins) := by
  simp only [shape_map, openingClaimsPinned]
  cases sys.preprocessedCommit <;>
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.map_filterMap, Function.comp_def, profile_open, List.length_cons,
      List.length_nil]
  refine congrArg (fun x => _ ++ [x]) (List.filterMap_congr rfl fun ci _ => ?_)
  split
  · rfl
  · cases (activeIndices proof.active).idxOf? ci <;>
      simp only [Option.map_some, profile_open, List.length_cons, List.length_nil]

theorem hidden_shape (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath)
    (pins : Array (Array GoldilocksExt5)) (zeta z0 : GoldilocksExt5) :
    claimShape (openingClaimsPinnedZk sys proof zeta z0 pins) =
      claimShape (openingClaimsPinnedZk sys proof 0 0 pins) := by
  simp only [shape_map, openingClaimsPinnedZk]
  cases sys.preprocessedCommit <;> cases usesAccMask (activeIndices proof.active).length <;>
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.map_filterMap, Function.comp_def, profile_open, List.length_cons,
      List.length_nil, Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine congrArg (fun x => _ ++ [x]) (List.filterMap_congr rfl fun ci _ => ?_)
    split
    · rfl
    · cases (activeIndices proof.active).idxOf? ci <;>
        simp only [Option.map_some, profile_open, List.length_cons, List.length_nil]

/-- Tensor draws, input openings, and folding rounds for one shard.
The query witness and indices share the final squeeze stream. -/
def shardOpeningCost (p : FriParams) (sh : ClaimShape) : Nat :=
  Tail.cost p sh (scheduleOfShape p sh) +
    (inputCost p sh + foldCost p.numQueries (logMaxHeight p.logBlowup sh) (scheduleOfShape p sh))

theorem bound_claims (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (s : State) (p : FriParams) (claims : Claims)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) (H : Oracle)
    (floor : meetsCdhz25FloorFri 0 p = true) :
    (calls H (claimsJob sampling input fri s p claims proof)).length ≤
      shardOpeningCost p (claimShape claims) := by
  unfold claimsJob
  dsimp only
  split
  · rw [calls_bind, List.length_append]
    exact Nat.add_le_add (Tail.transcript_footprint _ _ _ _ _ _ _ floor).2
      (opening_footprint _ _ _ _ _ _ _).2
  · exact Nat.zero_le _

abbrev Cost (P : Type) := Array (Array GoldilocksExt5) →
  Proof Goldilocks GoldilocksExt5 Digest64 P P → Nat

/-- The two main challenges precede every opening check. Evaluating just
the dimensions at zero points is justified by plain_shape and hidden_shape.
The challenger and claim values in the execution are unchanged. -/
def plainCost (k : DecodedV7Key) : Cost TransparentPath := fun pins proof =>
  2 * extBudget +
    shardOpeningCost k.sys.fri (claimShape (openingClaimsPinned k.sys proof 0 0 pins))

def hiddenCost (k : DecodedV7ZkKey) : Cost HiddenPath := fun pins proof =>
  2 * extBudget +
    shardOpeningCost k.sys.fri (claimShape (openingClaimsPinnedZk k.sys proof 0 0 pins))

theorem bound_plain (k : DecodedV7Key) (H : Oracle)
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ctx : Prefix) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath) :
    (calls H (plainJob k ctx pins i proof)).length ≤ plainCost k pins proof := by
  simp only [plainJob, calls_bind, List.length_append, calls, List.length_nil, Nat.add_zero, plainCost]
  apply Nat.add_le_add (length_le (bound_main _ _))
  let ch := (mainJob (observe ctx.2.2.2 (observeNat i)) proof).run H
  rw [← plain_shape _ _ _ ch.zeta ctx.1.1]
  exact bound_claims _ _ _ _ _ _ _ floor

theorem bound_hidden (k : DecodedV7ZkKey) (H : Oracle)
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ctx : Prefix) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath) :
    (calls H (hiddenJob k ctx pins i proof)).length ≤ hiddenCost k pins proof := by
  simp only [hiddenJob, calls_bind, List.length_append, calls, List.length_nil, Nat.add_zero, hiddenCost]
  apply Nat.add_le_add (length_le (bound_main _ _))
  let ch := (mainJob (observe ctx.2.2.2 (observeNat i)) proof).run H
  rw [← hidden_shape _ _ _ ch.zeta ctx.1.1]
  exact bound_claims _ _ _ _ _ _ _ floor

/-- One initialization query and at most three extension draws before
entering the shard loop. -/
theorem bound_prefix (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P)
    (initial : init.QueryBound 1) :
    (prefixJob init sys pb).QueryBound (1 + 3 * extBudget) := by
  unfold prefixJob
  exact initial.bind fun _ =>
    (bound_sampleExt _).bind (m := 2 * extBudget) fun _ =>
      (bound_lookup _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

/-- Count the shared prefix once, then each zipped shard in wire order. -/
def cost (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Cost P) : Nat :=
  let shards := (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx
  (1 + 3 * extBudget) +
    (shards.map fun (pair, i) => step (pb.pinned.getD i #[]) pair.2).sum

private theorem flat_bound {A : Type} (xs : List A) (log : A → List Entry) (cap : A → Nat)
    (step : ∀ x, (log x).length ≤ cap x) :
    (xs.flatMap log).length ≤ (xs.map cap).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (step x) ih

theorem bound_records (H : Oracle) (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Step P)
    (cap : Cost P) (initial : init.QueryBound 1)
    (bounded : ∀ ctx pins i proof, (calls H (step ctx pins i proof)).length ≤ cap pins proof) :
    (records H init sys pb step).length ≤ cost pb cap := by
  unfold records cost
  rw [List.length_append]
  exact Nat.add_le_add (length_le (bound_prefix init sys pb initial))
    (flat_bound _ _ _ fun _ => bounded _ _ _ _)

end Batch

/-- A pre-execution cap for the successful transparent body, determined
solely by the decoded key and the bytes after the envelope header. -/
def checkCost (k : DecodedV7Key) (body : ByteArray) : Nat :=
  match decodeV7ProofBytes body with
  | none => 0
  | some pb => Batch.cost pb (Batch.plainCost k)

theorem bound_check (H : Oracle) (k : DecodedV7Key) (body : ByteArray)
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true) :
    (checkCalls H k body).length ≤ checkCost k body := by
  unfold checkCalls checkCost
  cases decodeV7ProofBytes body with
  | none => exact Nat.le_refl _
  | some pb =>
    exact Batch.bound_records _ _ _ _ _ _ (bound_beginBatch k) (Batch.bound_plain k H floor)

/-- The corresponding cap for the hiding body, including masked matrices. -/
def checkZkCost (k : DecodedV7ZkKey) (body : ByteArray) : Nat :=
  match decodeV7ZkProofBytes body with
  | none => 0
  | some pb => Batch.cost pb (Batch.hiddenCost k)

theorem bound_checkZk (H : Oracle) (k : DecodedV7ZkKey) (body : ByteArray)
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true) :
    (checkZkCalls H k body).length ≤ checkZkCost k body := by
  unfold checkZkCalls checkZkCost
  cases decodeV7ZkProofBytes body with
  | none => exact Nat.le_refl _
  | some pb =>
    exact Batch.bound_records _ _ _ _ _ _ (bound_beginZkBatch k) (Batch.bound_hidden k H floor)

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Batch.plain_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Batch.plain_shape

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Batch.hidden_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Batch.hidden_shape

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.bound_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_check

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.bound_checkZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_checkZk

end Footprint
end Ix.Cert.Whir.SingleDigest
