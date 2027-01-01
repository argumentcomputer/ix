import Ix.Cert.Whir.SingleDigestOpenings
import CryptixProofs.CertiFRI.Theory.Oracle.Relabel
import CryptixProofs.CertiFRI.Exec.Stark.PrunedTensor
import CryptixProofs.CertiFRI.Exec.Stark.HidingModel

/-! # Finite single-digest records for the executed Merkle verifier

Each entry is an initialized BLAKE2b state, full message and one 64-byte
answer. Repeated queries remain visible and count each time. Restoration
and verification use the certified oracle computations, with the challenge
constructor excluded by its empty message type. This gives a deterministic
replay theorem without assuming that the records belong to a quantum
oracle database.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Digest64 PrunedPaths restorePaths prunedMmcs)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.Oracle (OracleComp FSQuery HashQuery MerkleAnswer hasherOf
  verifyOpeningsM run_verifyOpeningsM queryBound_verifyOpeningsM)
open Cryptix.CertiFRI.Exec.Stark (restorePathsM run_restorePathsM queryBound_restorePathsM
  dimsZk maxLogHeight_dimsZk)
open Cryptix.Merkle.Blake2b8Way (Salt64)
open Direct.Openings (Rows)
open private Direct.hasher from Ix.Cert.Whir.SingleDigestDirect

namespace Footprint

abbrev Entry := Input × Digest64
abbrev Job (α : Type) := OracleComp (fun _ : Input => Digest64) α

/-- Chronological records of the query actually selected at every branch. -/
def calls {α : Type} (H : Oracle) : Job α → List Entry
  | .pure _ => []
  | .queryBind x k => (x, H x) :: calls H (k (H x))

def Agrees (H : Oracle) (events : List Entry) : Prop :=
  ∀ e ∈ events, H e.1 = e.2

def Covers {α : Type} (H : Oracle) (f : Oracle → α) (events : List Entry) : Prop :=
  Agrees H events ∧ ∀ G, Agrees G events → f G = f H

variable {α : Type} {H G : Oracle}

theorem valid (H : Oracle) (c : Job α) : Agrees H (calls H c) := by
  induction c with
  | pure a => simp [Agrees, calls]
  | queryBind x k ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · rfl
    · exact ih (H x) e tail

theorem replay (c : Job α) (h : Agrees G (calls H c)) :
    c.run G = c.run H ∧ calls G c = calls H c := by
  induction c with
  | pure a => exact ⟨rfl, rfl⟩
  | queryBind x k ih =>
    have same : G x = H x := h (x,H x) (by simp [calls])
    have tail := ih (H x) fun e mem => h e (List.mem_cons_of_mem _ mem)
    simp only [calls, OracleComp.run_queryBind, same, tail.1, tail.2, and_self]

theorem length_le {c : Job α} {n : Nat} (h : c.QueryBound n) :
    (calls H c).length ≤ n := by
  induction c generalizing n with
  | pure _ => simp [calls]
  | queryBind x k ih =>
    cases n with
    | zero => cases h
    | succ n => exact Nat.succ_le_succ (ih (H x) (h (H x)))

theorem covers (H : Oracle) (c : Job α) {f : Oracle → α} (run : ∀ G, c.run G = f G) :
    Covers H f (calls H c) := by
  refine ⟨valid H c, fun G h => ?_⟩
  rw [← run G, ← run H, (replay c h).1]

variable {T : Type}

private abbrev Request (T : Type) := FSQuery Empty (fun _ => Empty) (HashQuery T Digest64)
private abbrev Response (T : Type) := MerkleAnswer Empty (fun _ => Empty) T Digest64

private def address (leaf node : Blake2bDomain) (encode : Array T → ByteArray) :
    Request T → Input
  | .chal _ m => nomatch m
  | .other (.rows row) => query leaf (encode row)
  | .other (.node l r) => query node (l.toBytes ++ r.toBytes)

private def response : ∀ x : Request T, Digest64 → Response T x
  | .chal _ m, _ => nomatch m
  | .other _, d => d

private def route (leaf node : Blake2bDomain) (encode : Array T → ByteArray)
    (c : OracleComp (Response T) α) : Job α :=
  c.mapQueries (address leaf node encode) response

private theorem routed (H : Oracle) (leaf node : Blake2bDomain)
    (encode : Array T → ByteArray) :
    hasherOf (fun x => response x (H (address leaf node encode x))) =
      Direct.hasher (whir H) leaf node encode := rfl

variable (leaf node : Blake2bDomain) (encode : Array T → ByteArray)
    (root : Digest64) (dims : Array Dimensions) (indices : Array Nat) (rows : Rows T)
    (proof : PrunedPaths Digest64)

/-- Replay the actual pruned frontier restoration, then the path checks. -/
def prunedJob : Job Bool :=
  (route leaf node encode (restorePathsM dims indices rows proof)).bind fun result =>
    match result with
    | none => .pure false
    | some paths => route leaf node encode (verifyOpeningsM root dims indices rows paths)

theorem run_pruned (H : Oracle) :
    (prunedJob leaf node encode root dims indices rows proof).run H =
      (prunedMmcs (Direct.hasher (whir H) leaf node encode)).verifyMultiBatch
        root dims indices rows proof := by
  unfold prunedJob route
  rw [OracleComp.run_bind, OracleComp.run_mapQueries, run_restorePathsM, routed]
  unfold prunedMmcs
  dsimp only
  cases restorePaths (Direct.hasher (whir H) leaf node encode) dims indices rows proof with
  | none => rfl
  | some paths =>
    rw [OracleComp.run_mapQueries, run_verifyOpeningsM, routed]

def budget (dims : Array Dimensions) (indices : Array Nat) : Nat :=
  2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))

theorem bound_pruned :
    (prunedJob leaf node encode root dims indices rows proof).QueryBound (budget dims indices) := by
  unfold prunedJob route budget
  rw [two_mul]
  refine OracleComp.QueryBound.bind (OracleComp.queryBound_mapQueries _ _ _ _
    (queryBound_restorePathsM dims indices rows proof)) ?_
  rintro (_ | paths)
  · exact OracleComp.queryBound_pure _ _
  · exact OracleComp.queryBound_mapQueries _ _ _ _
      (queryBound_verifyOpeningsM root dims indices rows paths)

/-- Retain the leaf preimage or the two ordered child digests of a node. -/
def MerkleInput (x : Input) : Prop :=
  (∃ row, x = query leaf (encode row)) ∨
  (∃ l r : Digest64, x = query node (l.toBytes ++ r.toBytes))

private theorem typed_route (H : Oracle) (c : OracleComp (Response T) α) :
    ∀ e ∈ calls H (route leaf node encode c), MerkleInput leaf node encode e.1 := by
  induction c with
  | pure _ => simp [route, OracleComp.mapQueries, calls]
  | queryBind x k ih =>
    intro e mem
    simp only [route, OracleComp.mapQueries, calls, List.mem_cons] at mem
    rcases mem with rfl | rest
    · cases x with
      | chal _ m => cases m
      | other request =>
        cases request with
        | rows row => exact .inl ⟨row, rfl⟩
        | node l r => exact .inr ⟨l,r,rfl⟩
    · exact ih _ _ rest

theorem calls_bind {β : Type} (H : Oracle) (c : Job α) (k : α → Job β) :
    calls H (c.bind k) = calls H c ++ calls H (k (c.run H)) := by
  induction c with
  | pure _ => rfl
  | queryBind _ _ ih =>
    simp only [OracleComp.queryBind_bind, OracleComp.run_queryBind, calls, List.cons_append, ih]

theorem typed_pruned (H : Oracle) :
    ∀ e ∈ calls H (prunedJob leaf node encode root dims indices rows proof),
      MerkleInput leaf node encode e.1 := by
  intro e mem
  rw [prunedJob, calls_bind, List.mem_append] at mem
  rcases mem with first | last
  · exact typed_route leaf node encode H _ _ first
  · split at last
    · cases last
    · exact typed_route leaf node encode H _ _ last

theorem pruned_footprint (H : Oracle) :
    let log := calls H (prunedJob leaf node encode root dims indices rows proof)
    Covers H (fun G =>
      (prunedMmcs (Direct.hasher (whir G) leaf node encode)).verifyMultiBatch
        root dims indices rows proof) log ∧
    log.length ≤ budget dims indices ∧ (∀ e ∈ log, MerkleInput leaf node encode e.1) :=
  ⟨covers _ _ (run_pruned leaf node encode root dims indices rows proof),
   length_le (bound_pruned leaf node encode root dims indices rows proof),
   typed_pruned leaf node encode root dims indices rows proof H⟩

section Hiding

private def prepare (dims : Array Dimensions) (indices : Array Nat)
    (rows : Rows T) (p : Direct.HiddenPath) : Option (List (Array (Array (T ⊕ Salt64)))) :=
  (indices.toList.zip rows.toList).mapM fun (index, row) =>
    (saltRowsAt dims.toList p.salts indices index).map fun salts =>
      row.map (·.map Sum.inl) ++ salts.toArray

private def validSalts (dims : Array Dimensions) (indices : Array Nat)
    (rows : Rows T) (p : Direct.HiddenPath) : Bool :=
  let groups := saltGroups dims.toList
  rows.size == indices.size && rows.all (·.size == dims.size) &&
    p.salts.size == (if indices.isEmpty then 0 else groups.length) &&
    groups.zipIdx.all (fun (h, g) =>
      (p.salts.getD g #[]).size == (saltNodes (Merkle.maxLogHeight dims.toList - h) indices).length)

/-- The hiding shape and salt checks run before there is a hash query.
A valid salt layout gives precisely the extended rows checked inside hidingMmcs. -/
def hidingJob (leaf node : Blake2bDomain) (encodeSalt : Array (T ⊕ Salt64) → ByteArray)
    (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (rows : Rows T) (p : Direct.HiddenPath) : Job Bool :=
  if validSalts dims indices rows p then
    match prepare dims indices rows p with
    | none => .pure false
    | some ext =>
      prunedJob leaf node encodeSalt root (dimsZk 1 dims) indices ext.toArray p.pruned
  else .pure false

theorem run_hiding (leaf node : Blake2bDomain) (encodeSalt : Array (T ⊕ Salt64) → ByteArray)
    (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (rows : Rows T) (p : Direct.HiddenPath) (H : Oracle) :
    (hidingJob leaf node encodeSalt root dims indices rows p).run H =
      (hidingMmcs (prunedMmcs (Direct.hasher (whir H) leaf node encodeSalt))).verifyMultiBatch
        root dims indices rows p := by
  unfold hidingJob
  cases hv : validSalts dims indices rows p with
  | false =>
    unfold validSalts at hv
    simp only [hidingMmcs, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      OracleComp.run_pure]
  | true =>
    unfold validSalts at hv
    cases prep : prepare dims indices rows p with
    | none =>
      unfold prepare at prep
      simp only [hidingMmcs, hv, Bool.true_and, ↓reduceIte, prep, OracleComp.run_pure]
    | some ext =>
      unfold prepare at prep
      simp only [hidingMmcs, hv, Bool.true_and, ↓reduceIte, prep]
      exact run_pruned _ _ _ _ _ _ _ _ H

theorem hiding_footprint (leaf node : Blake2bDomain) (encodeSalt : Array (T ⊕ Salt64) → ByteArray)
    (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (rows : Rows T) (p : Direct.HiddenPath) (H : Oracle) :
    let log := calls H (hidingJob leaf node encodeSalt root dims indices rows p)
    Covers H (fun G =>
      (hidingMmcs (prunedMmcs (Direct.hasher (whir G) leaf node encodeSalt))).verifyMultiBatch
        root dims indices rows p) log ∧
    log.length ≤ budget dims indices ∧ (∀ e ∈ log, MerkleInput leaf node encodeSalt e.1) := by
  refine ⟨covers _ _ (run_hiding leaf node encodeSalt root dims indices rows p), ?_⟩
  unfold hidingJob
  split
  · cases prepare dims indices rows p with
    | none => simp [calls]
    | some ext =>
      have b := (pruned_footprint leaf node encodeSalt root (dimsZk 1 dims) indices
        ext.toArray p.pruned H).2
      simpa only [budget, maxLogHeight_dimsZk] using b
  · simp [calls]

end Hiding

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.replay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms replay

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.length_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms length_le

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.pruned_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pruned_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.hiding_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_footprint

end Footprint
end Ix.Cert.Whir.SingleDigest
