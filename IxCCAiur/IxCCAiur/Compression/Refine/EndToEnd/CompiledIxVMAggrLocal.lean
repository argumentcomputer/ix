import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrChecks

/-! # Extract from decoded observations under one allowed-program blob

A node contributes its own key exactly once. The accepted verifier step
selects the correct child family by its digest check. The two key candidates
are distinguished by their actual digests, without a hash injectivity premise.
The selector also binds the first public digest to the supplied blob. -/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrChecks

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec

open private checkSlot
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrChecks
open private accepted_slots
  VerifiedSlot
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

def allowedDigest (allow : ByteList) : Digest32Words := packDigest (blake3HashBytes allow)

def keyDigest (k : Key) : Digest32Words :=
  allowedDigest (ofUInt8List (encodeKey k).data.toList)

/-- The allowed-program checks are independent of the graph depth. -/
def checkPolicy (kA kV : Key) (idxA idxV : Nat) (allow : ByteList) : Bool :=
  let ap := (parseAllowedBlob (allowedDigest allow) allow).val
  checkKeys kA kV && ap.aggrIdx == idxA && ap.verifyIdx == idxV &&
    digest32WordsEq (keyDigest kA) ap.ixvmVkDigest != 1 &&
    digest32WordsEq (keyDigest kV) ap.selfVkDigest != 1

/-- Select the observations for this allowed blob. A missing aggregate step
is rejected by checkVisits because a terminal node must carry the IxVM key. -/
def select (allow : ByteList) (raw : ByteNode → Option AggrStepWitness)
    (n : ByteNode) : Option AggrStepWitness :=
  (raw n).filter fun s =>
    (byteListToByteArray s.allowedBytes).data == (byteListToByteArray allow).data

/-- The raw bytes of each node must match the key of its own execution. -/
def checkVisits (kA kV : Key) (read : ByteNode → Option AggrStepWitness) :
    Nat → ByteNode → Bool
  | 0, n => (read n).isNone && n.1.data == (encodeKey kV).data
  | d+1, n =>
    match read n with
    | none => n.1.data == (encodeKey kV).data
    | some s => n.1.data == (encodeKey kA).data &&
        decide (s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18) &&
        (slotNodes s).all (checkVisits kA kV read d)

variable {kA kV : Key} {idxA idxV : Nat} {allow : ByteList} {n : ByteNode}
  {raw read : ByteNode → Option AggrStepWitness} {d : Nat}
  {source : Generic.Source Fp} {entry : String} {s : AggrStepWitness}

private theorem of_bytes_eq {a b : ByteList} (ha : ValidBytes a) (hb : ValidBytes b)
    (eq : byteListToByteArray a = byteListToByteArray b) : a = b := by
  have h := congrArg (fun x => ofUInt8List x.data.toList) eq
  simpa only [byteListToByteArray, List.toList_toArray,
    ofUInt8List_byteListToUInt8List ha, ofUInt8List_byteListToUInt8List hb] using h

private theorem keyDigest_eq {w : ChildProofWitness} {k : Key}
    (h : ValidBytes w.vkBytes) (hk : (childNode w).1 = encodeKey k) :
    keyDigest k = packDigest (blake3HashBytes w.vkBytes) := by
  rw [keyDigest, ← hk]
  simp only [childNode, byteListToByteArray, List.toList_toArray,
    ofUInt8List_byteListToUInt8List h, allowedDigest]

private theorem visits_key (h : checkVisits kA kV read d n = true) :
    n.1 = encodeKey kA ∨ n.1 = encodeKey kV := by
  cases d with
  | zero => exact .inr (ByteArray.ext (eq_of_beq (Bool.and_eq_true_iff.mp h).2))
  | succ d =>
    rw [checkVisits] at h
    split at h
    · exact .inr (ByteArray.ext (eq_of_beq h))
    · simp only [Bool.and_eq_true] at h
      exact .inl (ByteArray.ext (eq_of_beq h.1.1))

private theorem slot_of_visits {ad : Digest32Words} {ap : AllowedParams}
    {kind : Nat} {w : ChildProofWitness}
    (na : digest32WordsEq (keyDigest kA) ap.ixvmVkDigest ≠ 1)
    (nv : digest32WordsEq (keyDigest kV) ap.selfVkDigest ≠ 1)
    (hw : VerifiedSlot ap ad kind w)
    (h : checkVisits kA kV read d (childNode w) = true) :
    checkSlot kA kV kind w = true := by
  obtain ⟨casesK, dig, hd⟩ := hw
  have hv := hd.child.accepted.valid_keyBytes
  have eq := hd.vk_pin
  unfold checkSlot
  rcases casesK with rfl | rfl
  · rcases visits_key h with ha | hvk
    · exact (na ((digest32WordsEq_eq_one_iff _ _).mpr ((keyDigest_eq hv ha).trans eq))).elim
    · simp [hvk]
  · rcases visits_key h with ha | hvk
    · simp [ha]
    · exact (nv ((digest32WordsEq_eq_one_iff _ _).mpr ((keyDigest_eq hv hvk).trans eq))).elim

/-- The first digest is a consequence of the selected envelope and its
successful verifier call. Local executions need not posit a common digest. -/
theorem selected_execution (canonical : ValidBytes allow)
    (exec : ∀ m s, raw m = some s → ∃ ad od, LocalExecution source entry idxA m ad od s)
    (hr : select allow raw n = some s) :
    s.allowedBytes = allow ∧ ∃ od, LocalExecution source entry idxA n (allowedDigest allow) od s := by
  obtain ⟨hs, he⟩ := Option.filter_eq_some_iff.mp hr
  obtain ⟨ad, od, ev⟩ := exec n s hs
  have hb := (verifyAggregateStep_sound ev.step.2).allowed_ok
  have eq := of_bytes_eq hb.valid_bytes canonical (ByteArray.ext (eq_of_beq he))
  refine ⟨eq, od, ?_⟩
  rw [← eq, allowedDigest, hb.digest_eq]
  exact ev

theorem graph_of_visits (policy : checkPolicy kA kV idxA idxV allow = true)
    (canonical : ValidBytes allow)
    (exec : ∀ m s, raw m = some s → ∃ ad od, LocalExecution source entry idxA m ad od s)
    (h : checkVisits kA kV (select allow raw) d n = true) :
    checkGraph kA kV idxA idxV (allowedDigest allow) (select allow raw) d n = true := by
  simp only [checkPolicy, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at policy
  obtain ⟨_, ha, hv, na, nv⟩ := policy
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    rw [checkVisits] at h
    rw [checkGraph]
    cases hr : select allow raw n with
    | none => rw [hr] at h; exact h
    | some s =>
      rw [hr] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨eq, od, ev⟩ := selected_execution canonical exec hr
      obtain ⟨left, right⟩ := accepted_slots (verifyAggregateStep_sound ev.step.2) h.1.2
      rw [eq] at left right
      have slots := List.all_eq_true.mp h.2
      simp only [Bool.and_eq_true]
      refine ⟨⟨h.1.1, ?_⟩, List.all_eq_true.mpr (fun m hm => ih (slots m hm))⟩
      simp only [checkStep, eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨⟨⟨h.1.2, ha⟩, hv⟩, slot_of_visits na nv left (slots _ ?_)⟩, ?_⟩
      · unfold slotNodes
        split <;> simp
      · by_cases lt : s.shape < 2
        · exact .inl lt
        · exact .inr (slot_of_visits na nv (right (Nat.le_of_not_gt lt))
            (slots _ (by simp [slotNodes, lt])))

/-- The graph check has one byte comparison per visited key, with the
root required to have a decoded aggregate observation. -/
def checkObserved (kA kV : Key) (idxA idxV : Nat) (blob : ByteArray)
    (raw : ByteNode → Option AggrStepWitness) (d : Nat) (n : ByteNode) : Bool :=
  let allow := ofUInt8List blob.data.toList
  let read := select allow raw
  checkPolicy kA kV idxA idxV allow && (read n).isSome && checkVisits kA kV read d n

theorem absent_root (kA kV : Key) (idxA idxV : Nat) (blob : ByteArray)
    (raw : ByteNode → Option AggrStepWitness) (d : Nat) (n : ByteNode)
    (h : raw n = none) : checkObserved kA kV idxA idxV blob raw d n = false := by
  simp [checkObserved, select, h]

theorem zero_depth (kA kV : Key) (idxA idxV : Nat) (blob : ByteArray)
    (raw : ByteNode → Option AggrStepWitness) (n : ByteNode) :
    checkObserved kA kV idxA idxV blob raw 0 n = false := by
  simp only [checkObserved, checkVisits]
  cases select (ofUInt8List blob.data.toList) raw n <;> simp

/-- Whole-batch extraction using only the raw local execution observations and
one allowed-program blob. No equality of child keys to the selected family,
caller-provided root key or common input digest is assumed. -/
theorem extract_of_observations {blob : ByteArray}
    (ok : checkObserved kA kV idxA idxV blob raw d n = true)
    (exec : ∀ m s, raw m = some s → ∃ ad od, LocalExecution source entry idxA m ad od s)
    (log : Log ByteAns) :
    let allow := ofUInt8List blob.data.toList
    let ad := allowedDigest allow
    ∃ od t, BoundClaim idxA n ad od ∧ verifyAggregateRoot ad od t = 1 ∧
      SubtreesAccepted ad t ∧
      PcdAggrTreeLeavesInPcd8 kA kV idxV (children (select allow raw)) n d log ad t := by
  simp only [checkObserved, Bool.and_eq_true] at ok
  obtain ⟨⟨policy, root⟩, visit⟩ := ok
  have valid := validBytes_ofUInt8List blob.data.toList
  have graph := graph_of_visits policy valid exec visit
  have pins : checkKeys kA kV = true := by
    simp only [checkPolicy, Bool.and_eq_true, and_assoc] at policy
    exact policy.1
  have key : n.1 = encodeKey kA := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp root
    cases d with
    | zero => simp [checkVisits, hs] at visit
    | succ d =>
      simp only [checkVisits, hs, Bool.and_eq_true] at visit
      exact ByteArray.ext (eq_of_beq visit.1.1)
  exact extract_of_checks pins key graph (fun _ _ hs => (selected_execution valid exec hs).2) log

end Refine.EndToEnd.CompiledIxVMAggrChecks
