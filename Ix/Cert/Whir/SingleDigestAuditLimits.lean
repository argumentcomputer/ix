import Ix.Cert.Whir.SingleDigestExecution
import CryptixProofs.CertiFRI.Exec.Setup

/-! # A uniform deterministic call bound for accepted direct v7 envelopes

The same tensor guard is checked on the actual claims of both modes.
After each positive fold the next tree is shorter. Accounting for these
decreasing heights gives a bound even when all 4096 shards and the full
two-byte range of query counts are allowed. This bound concerns the finite
single-digest replay and assumes no distribution on oracle answers.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cert.MultiStark.V7PureVerifierSound (meetsCdhz25FloorFri_cases v7BatchPreambleOkWith_sound)
open _root_.MultiStark.V7.PureVerifierV7
open private BatchHashes V7ChState verifyEnvelopeUsing openingClaimsPinnedZk
  from MultiStark.Modules.V7.PureVerifierV7
open private Direct.transparentShardWith Direct.zkShardWith Direct.transparentChecksWith
  Direct.zkChecksWith from Ix.Cert.Whir.SingleDigestBatch
open private bind_throw except_ok_else except_ok_then except_assert except_reject
  from Ix.Cert.IxVMBridge.V7Envelope
open private read_header from Ix.Cert.Whir.SingleDigestExecution

namespace Limits

private theorem map_bound {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem flat_bound {A : Type} (xs : List A) (f : A → Nat) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

private theorem range_mono {a b : Nat} (g : Nat → Nat) (h : a ≤ b) :
    ((List.range a).map g).sum ≤ ((List.range b).map g).sum := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    exact ih.trans (Nat.le_add_right _ _)

private theorem sum_scale (xs : List Nat) (q : Nat) (f : Nat → Nat) :
    (xs.map fun i => 2 * (q * f i)).sum = q * (xs.map fun i => 2 * f i).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add,
      Nat.mul_left_comm 2 q]

private theorem count_pos {xs : List Nat} (pos : ∀ x ∈ xs, 1 ≤ x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (pos x List.mem_cons_self) (ih fun y hy => pos y (List.mem_cons_of_mem _ hy))

private theorem cumulative {xs : List Nat} (pos : ∀ x ∈ xs, 1 ≤ x) {i : Nat}
    (hi : i < xs.length) : i + 1 ≤ cumLogArity xs (i + 1) := by
  have h := count_pos (xs := xs.take (i+1)) fun a ha => pos a (List.mem_of_mem_take ha)
  rw [List.length_take, Nat.min_eq_left hi] at h
  exact h

variable {p : FriParams} {sh : ClaimShape} {rounds : List Nat}

/-- Each of at most four commitment batches has log-height at most 32. -/
theorem inputs (n : logMaxHeight p.logBlowup sh ≤ 32) (count : sh.length ≤ 4) :
    inputCost p sh ≤ 776 * p.numQueries := by
  unfold inputCost
  apply le_trans (flat_bound _ _ (2 * (p.numQueries * (3 * 32 + 1))) ?_)
  · rw [List.length_range]
    apply le_trans (Nat.mul_le_mul_right _ count)
    omega
  · intro b _
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left 3 ((Exec.maxLogHeight_batchDims_le b).trans n)) 1))

/-- The next 21 trees have log-heights bounded by 31 down through 11.
The sum of twice (three times height plus one) is 2688. -/
theorem folds (q n : Nat) (height : n ≤ 32) (len : rounds.length ≤ 21)
    (pos : ∀ a ∈ rounds, 1 ≤ a) : foldCost q n rounds ≤ 2688 * q := by
  let f := fun i : Nat => 3 * (32 - (i+1)) + 1
  let g := fun i : Nat => 2 * (q * f i)
  unfold foldCost
  apply le_trans (b := ((List.range rounds.length).map g).sum)
  · apply map_bound
    intro i hi
    have dropped := cumulative pos (List.mem_range.mp hi)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    unfold f
    omega
  · apply le_trans (range_mono g len)
    unfold g
    rw [sum_scale, Nat.mul_comm 2688]
    apply Nat.mul_le_mul_left
    unfold f
    decide +kernel

private theorem final_height (floor : meetsCdhz25FloorFri 0 p = true) :
    11 ≤ p.logFinalHeight := by
  obtain ⟨_, _, final, _, _, branch⟩ := meetsCdhz25FloorFri_cases floor
  unfold FriParams.logFinalHeight
  rcases branch with ⟨b, _⟩ | ⟨b, _⟩ | rfl
  · omega
  · omega
  · decide

/-- Includes two main draws, at most 32 tensor draws and 21 fold challenges,
one final absorb, the shared squeeze blocks and every opening. -/
def shard (q : Nat) : Nat := 2256 + (q + 8) / 8 + 3464 * q

theorem shard_cap (floor : meetsCdhz25FloorFri 0 p = true)
    (cap : tensorCapOk p sh = true) (count : sh.length ≤ 4)
    (checked : scheduleValid p sh (scheduleOfShape p sh) = true) :
    2 * extBudget + Batch.shardOpeningCost p sh ≤ shard p.numQueries := by
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true,
    decide_eq_true_eq] at cap
  simp only [scheduleValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at checked
  have pos : ∀ a ∈ scheduleOfShape p sh, 1 ≤ a := fun a h => (checked.1.1 a h).1
  have len : (scheduleOfShape p sh).length ≤ 21 := by
    have rounds_le_sum := count_pos pos
    have final := final_height floor
    omega
  have draws : tensorNumChallenges (maxWidth sh) +
      tensorNumChallenges (maxOpeningsPerHeight p.logBlowup sh) ≤ 32 := of_decide_eq_true cap.2
  have hi := inputs cap.1 count
  have hf := folds p.numQueries _ cap.1 len pos
  unfold Batch.shardOpeningCost Tail.cost shard extBudget
  omega

private theorem schedule {S : Type}
    {input : Mmcs Goldilocks Digest64} {fri : Mmcs GoldilocksExt5 Digest64}
    {chal : Challenger S Goldilocks GoldilocksExt5 Digest64} {s : S}
    {cs : Direct.Openings.Claims}
    {proof : FriProof Goldilocks GoldilocksExt5 Digest64 input.MultiProof fri.MultiProof}
    (ok : verifyClaimsFromTensorMultiArity input fri chal s p cs proof = true) :
    scheduleValid p (claimShape cs) (scheduleOfShape p (claimShape cs)) = true := by
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at ok
  have shape := ok.2.1
  simp only [shapeOkMultiArity, Bool.and_eq_true] at shape
  exact shape.1.1.1.1.1.1.1.1.1.1.2

variable {hs : BatchHashes} {s : V7ChState} {hdr : ShardHeader Goldilocks Digest64}
    {pins : Array (Array GoldilocksExt5)} {i : Nat} {z0 beta gamma : GoldilocksExt5}

private theorem plain_cap {k : DecodedV7Key}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 Direct.TransparentPath Direct.TransparentPath}
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ok : Direct.transparentShardWith hs k z0 beta gamma s pins i hdr proof) :
    Batch.plainCost k pins proof ≤ shard k.sys.fri.numQueries := by
  obtain ⟨_, _, _, _, _, _, _, _, cap, run, _⟩ := ok
  have sched := schedule run
  erw [Batch.plain_shape] at cap sched
  apply shard_cap floor cap _ sched
  unfold openingClaimsPinned
  cases k.sys.preprocessedCommit <;> simp [claimShape]

private theorem hidden_cap {k : DecodedV7ZkKey}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 Direct.HiddenPath Direct.HiddenPath}
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ok : Direct.zkShardWith hs k z0 beta gamma s pins i hdr proof) :
    Batch.hiddenCost k pins proof ≤ shard k.sys.fri.numQueries := by
  obtain ⟨_, _, _, _, _, _, _, _, cap, run, _⟩ := ok
  have sched := schedule run
  erw [Batch.hidden_shape] at cap sched
  apply shard_cap floor cap _ sched
  unfold openingClaimsPinnedZk
  cases k.sys.preprocessedCommit <;> simp [claimShape]

/-- The header costs two calls. The prefix costs at most 124 and the
preamble caps the number of shards in the following loop at 4096. -/
def envelope (q : Nat) : Nat := 126 + V7_MAX_BATCH_SHARDS * shard q

private theorem batch_cap {P : Type} {policy : V7RomPolicy} {zk : Bool} {d w : Nat}
    {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (pre : v7BatchPreambleOkWith policy zk d w sys pb = true) (f : Batch.Cost P)
    (ok : ∀ pair i, (pair, i) ∈
        (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        f (pb.pinned.getD i #[]) pair.2 ≤ shard sys.fri.numQueries) :
    2 + Batch.cost pb f ≤ envelope sys.fri.numQueries := by
  have size : pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS :=
    (v7BatchPreambleOkWith_sound pre).2.1
  unfold Batch.cost envelope
  dsimp only
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_left
  apply le_trans (flat_bound _ _ (shard sys.fri.numQueries) ?_)
  · apply Nat.mul_le_mul_right
    rw [List.length_zipIdx, List.length_zip, Array.length_toList]
    exact (Nat.min_le_left _ _).trans size
  · rintro ⟨pair, i⟩ occurs
    exact ok pair i occurs

/-- The two bytes which the actual verifier compares to the key. -/
def queries (env : ByteArray) : Nat :=
  (env.get! 6).toNat + 256 * (env.get! 7).toNat

variable {H : Oracle} {vk wire env : ByteArray} {zk : Bool}

theorem accepted_queries (ok : Direct.verify H zk vk wire env = .ok ()) :
    if zk then ∀ k, Direct.zkKey H vk = some k → queries env = k.sys.fri.numQueries
    else ∀ k, Direct.key H vk = some k → queries env = k.sys.fri.numQueries := by
  cases zk <;> simp only [Direct.verify, verifyEnvelopeUsing, Bool.false_eq_true, ↓reduceIte,
    bind_throw, except_ok_else, except_ok_then] at ok ⊢
  all_goals
    intro k read
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ok⟩ := ok
    cases hc : decodeClaims wire <;> simp only [hc, except_ok_else] at ok
    · exact (except_reject _ ok).elim
    simp only [read, except_ok_else, except_assert] at ok
    have eq := ok.2.2.1
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at eq
    exact eq.1.1.1.1.2

/-- The per-shard and per-header checks restrict the byte-specific cap,
including the hiding case with its additional matrices. -/
theorem accepted_cost (ok : Direct.verify H zk vk wire env = .ok ()) :
    envelopeCost zk vk env ≤ envelope (queries env) := by
  cases zk with
  | false =>
    obtain ⟨k, _, pb, read, head, _, _, _, decoded, floor, pre, _, _, _, checks⟩ :=
      Direct.accepted_transparent_batch ok
    obtain ⟨_, _, _, stable⟩ := key_read read
    have fixed := stable (fun _ => k.vkDigest64) rfl
    have eq : queries env = k.sys.fri.numQueries := (accepted_queries ok : ∀ a,
      Direct.key H vk = some a → queries env = a.sys.fri.numQueries) k read
    simp only [envelopeCost, Bool.false_eq_true, ↓reduceIte, head, read_header,
      Option.getD_some, fixed, checkCost, decoded, eq]
    apply batch_cap pre
    intro pair i occurs
    exact plain_cap floor (checks.2.2.2.2.2.2.2 pair i occurs)
  | true =>
    obtain ⟨k, _, pb, read, head, _, _, _, decoded, floor, pre, _, _, checks⟩ :=
      Direct.accepted_hiding_batch ok
    obtain ⟨_, _, _, stable⟩ := zk_key_read read
    have fixed := stable (fun _ => k.vkDigest64) rfl
    have eq : queries env = k.sys.fri.numQueries := (accepted_queries ok : ∀ a,
      Direct.zkKey H vk = some a → queries env = a.sys.fri.numQueries) k read
    simp only [envelopeCost, ↓reduceIte, head, read_header,
      Option.getD_some, fixed, checkZkCost, decoded, eq]
    apply batch_cap pre
    intro pair i occurs
    exact hidden_cap floor (checks.2.2.2.2.2.2.2 pair i occurs)

/-- A count of 65535 is allowed by the two-byte field. The cap does
not silently restrict accepted keys to the preset value of 187. -/
theorem upper (env : ByteArray) : envelope (queries env) ≤ envelope 65535 := by
  have lo : (env.get! 6).toNat < 256 := (env.get! 6).toBitVec.isLt
  have hi : (env.get! 7).toNat < 256 := (env.get! 7).toBitVec.isLt
  unfold envelope shard queries V7_MAX_BATCH_SHARDS
  omega

theorem uniform : envelope 65535 < 2 ^ 40 := by decide

theorem presets : envelope 187 < 2 ^ 32 ∧ envelope 142 < 2 ^ 31 ∧ envelope 136 < 2 ^ 31 := by
  decide

/-- A single successful direct envelope gives a valid finite replay,
a query-count-specific bound and the same fixed cap across both modes. -/
theorem uniform_execution (ok : Direct.verify H zk vk wire env = .ok ()) :
    ∃ log : List Entry, log.length ≤ envelope (queries env) ∧ log.length < 2 ^ 40 ∧
      Covers H (fun G => Direct.verify G zk vk wire env) log := by
  obtain ⟨_, _, size, covered⟩ := bounded_execution ok
  have cap := size.trans (accepted_cost ok)
  exact ⟨_, cap, lt_of_le_of_lt (cap.trans (upper _)) uniform, covered⟩

/-- The same bound applies to acceptance by the installed callback. -/
theorem installed_uniform (ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope
    zk vk wire env = .ok ()) :
    ∃ log : List Entry, log.length ≤ envelope (queries env) ∧ log.length < 2 ^ 40 ∧
      Agrees concrete log ∧ ∀ G, Agrees G log → Direct.verify G zk vk wire env = .ok () := by
  rw [← Direct.installed] at ok
  obtain ⟨_, cap, size, valid, replay⟩ := uniform_execution ok
  exact ⟨_, cap, size, valid, fun G h => (replay G h).trans ok⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.shard_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shard_cap

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.accepted_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_queries

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.accepted_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_cost

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.uniform' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.presets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms presets

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.uniform_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_execution

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_uniform

end Limits
end Ix.Cert.Whir.SingleDigest.Footprint
