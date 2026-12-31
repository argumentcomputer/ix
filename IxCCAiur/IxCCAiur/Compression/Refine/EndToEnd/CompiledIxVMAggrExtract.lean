import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E

/-!
# Building the recursive aggregate from local executions

The old `CompiledAggrWitnessedRel` hides both public inputs existentially without
matching them to the node. This module binds both inputs to the claims bytes and
uses the child slots of the decoded envelope. The construction covers whole-batch
children only. Shapes 10–12 and 17 require separate knowledge arguments.

The historical extraction uses the v6 ten-field VM wire. It does not infer a full
claim digest from that wire. The extraction below applies to the compiled envelope verifier. It separates the
local execution and wire checks from the induction on the extracted PCD tree.
It does not give the handwritten aggregate program an envelope refinement.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrExtract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor8 ClaimsFor claimFp)
open Ix.Cert.ProgramBridge
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire (Key)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Refine.EndToEnd.CompiledPcd Refine.EndToEnd.CompiledIxVMAggrE2E

/-- The three complete byte strings in one child slot. -/
def childNode (w : ChildProofWitness) : ByteNode :=
  (byteListToByteArray w.vkBytes, byteListToByteArray w.claimsBytes,
    byteListToByteArray w.proofBytes)

/-- Whole-batch shapes have two child slots except for the two wrap shapes. -/
def slotNodes (s : AggrStepWitness) : List ByteNode :=
  if s.shape < 2 then [childNode s.child0] else [childNode s.child0, childNode s.child1]

/-- The executed kind-0 verifier of the historical 19-shape aggregator only accepts
ten-field child rows. The very same input bytes cannot decode to the 18-field v7
VM statement, for any function index or public digest. -/
theorem legacy_vm_child_excludes_v7 {ap : AllowedParams} {ad : Digest32Words}
    {w : ChildProofWitness} {idx : Nat} {d : Digest16}
    (accepted : (verifyChildDigestWithFloor 1 0 ap ad w).ok = 1) :
    ¬ ClaimsFor idx d (childNode w).2.1 := by
  have acceptedChild := verifyChildDigest_sound accepted
  have valid := acceptedChild.child.accepted.valid_claimsBytes
  have same : WireBridge.ofBytes (childNode w).2.1.data.toList = w.claimsBytes := by
    simp only [childNode, byteListToByteArray, List.toList_toArray,
      WireBridge.ofBytes_eq_ofUInt8List, ofUInt8List_byteListToUInt8List valid]
  have readOk := acceptedChild.child.accepted.claims_ok
  obtain ⟨c, hc, _, vm, _⟩ := acceptedChild.single_claim
  obtain ⟨width, _, _⟩ := vm rfl
  obtain ⟨cs, decode, rows⟩ := WireBridge.readClaims_decodeClaims (childNode w).2.1
    (by rw [same]; exact readOk)
  rw [same, hc] at rows
  rintro ⟨row, current, values⟩
  cases decode.symm.trans current
  have sameLength : u64ListLen c = row.toList.length :=
    (WireBridge.u64ListLen_eq c).trans (WireBridge.u64ListRel_length rows.1)
  have length := congrArg List.length values
  simp only [List.length_map, claimFp, List.length_cons, List.length_ofFn] at length
  omega

/-- Exact public input binding at a fixed entry index. -/
def BoundClaim (idx : ℕ) (n : ByteNode) (ad od : Digest32Words) : Prop :=
  ∃ a b : Digest8, ClaimsForOf idx (tupleWords (digestPair a b)) n.2.1 ∧
    digest32OfDigest8 a = ad ∧ digest32OfDigest8 b = od

theorem BoundClaim.unique {idx : ℕ} {n : ByteNode} {ad od ad' od' : Digest32Words}
    (h : BoundClaim idx n ad od) (h' : BoundClaim idx n ad' od') :
    ad = ad' ∧ od = od' := by
  obtain ⟨a, b, ⟨c, hc, hws⟩, rfl, rfl⟩ := h
  obtain ⟨a', b', ⟨c', hc', hws'⟩, rfl, rfl⟩ := h'
  cases hc.symm.trans hc'
  have he := hws.symm.trans hws'
  simp only [claimFpOf_digestPair, List.cons.injEq, true_and] at he
  have ha : a = a' := List.ofFn_injective (List.append_inj_left he (by simp))
  subst a'
  have hb : b = b' := List.ofFn_injective (List.append_cancel_left he)
  subst b'
  exact ⟨rfl, rfl⟩

variable {kA kV : Key} {idxA idxV : ℕ} {ad od : Digest32Words}

/-- Slot checks tie the wire-level claim to the digest in the pure decoder.
No child acceptance, extraction or semantic validity is asserted here. -/
def Slot (kA kV : Key) (idxA idxV : ℕ) (ad : Digest32Words)
    (kind : ℕ) (w : ChildProofWitness) : Prop :=
  ValidBytes w.vkBytes ∧ ValidBytes w.claimsBytes ∧ ValidBytes w.proofBytes ∧
  let cl := (aggrOnlyClaim (readClaims w.claimsBytes).val).claim
  if kind = 1 then
    u64ListLen cl = 18 ∧ IsAggrNode kA kV (childNode w) ∧
      BoundClaim idxA (childNode w) ad (extractRecursiveChildDigest w.claimsBytes)
  else
    IsVmNode kA kV (childNode w) ∧
      ∃ dd : Digest8, ClaimsFor8 idxV dd (childNode w).2.1 ∧
        digest32OfDigest8 dd = aggrClaimDigest cl 2

structure Layout (kA kV : Key) (idxA idxV : ℕ) (ad : Digest32Words)
    (s : AggrStepWitness) : Prop where
  whole : s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18
  left : Slot kA kV idxA idxV ad (stepHasRecChild0 s) s.child0
  right : 2 ≤ s.shape → Slot kA kV idxA idxV ad (stepHasRecChild1 s) s.child1

private theorem Slot.vm {kind : ℕ} {w : ChildProofWitness} {ap : AllowedParams}
    {dig : Digest32Words} (h : Slot kA kV idxA idxV ad kind w)
    (hw : ChildDigestAccepted 0 ap ad w dig) :
    IsVmNode kA kV (childNode w) ∧
    ∃ dd : Digest8, ClaimsFor8 idxV dd (childNode w).2.1 ∧ digest32OfDigest8 dd = dig := by
  obtain ⟨c, hc, _, hv, _⟩ := hw.single_claim
  obtain ⟨hlen, _, rfl⟩ := hv rfl
  have hs := h.2.2.2
  simp only [hc, aggrOnlyClaim, hlen] at hs
  split at hs
  · cases hs.1
  · exact hs

private theorem Layout.vm {s : AggrStepWitness} {w : ChildProofWitness}
    {ap : AllowedParams} {dig : Digest32Words} (h : Layout kA kV idxA idxV ad s)
    (hu : StepUsesChild s w) (hw : ChildDigestAccepted 0 ap ad w dig) :
    childNode w ∈ slotNodes s ∧ IsVmNode kA kV (childNode w) ∧
    ∃ dd : Digest8, ClaimsFor8 idxV dd (childNode w).2.1 ∧ digest32OfDigest8 dd = dig := by
  by_cases hwrap : s.shape < 2
  · have hw0 : w = s.child0 := by
      rcases (show s.shape = 0 ∨ s.shape = 1 by omega) with h0 | h1
      · simpa only [StepUsesChild, h0] using hu
      · simpa only [StepUsesChild, h1] using hu
    subst w
    exact ⟨by simp [slotNodes, hwrap], h.left.vm hw⟩
  · have hw01 : w = s.child0 ∨ w = s.child1 := by
      unfold StepUsesChild at hu
      split at hu <;> tauto
    rcases hw01 with rfl | rfl
    · exact ⟨by simp [slotNodes, hwrap], h.left.vm hw⟩
    · exact ⟨by simp [slotNodes, hwrap], (h.right (by omega)).vm hw⟩

private theorem Slot.recursive {kind : ℕ} {w : ChildProofWitness}
    (h : Slot kA kV idxA idxV ad kind w) (hk : kind = 1) :
    IsAggrNode kA kV (childNode w) ∧
      BoundClaim idxA (childNode w) ad (extractRecursiveChildDigest w.claimsBytes) := by
  have hs := h.2.2.2
  simp only [hk, ↓reduceIte] at hs
  exact hs.2

/-- A local compiled execution on the node's public input. Retain the verifier
equation, which the weaker mathematical step postcondition does not supply. -/
def LocalExecution (source : Generic.Source Fp) (entry : String)
    (idxA : ℕ) (n : ByteNode) (ad od : Digest32Words) (s : AggrStepWitness) : Prop :=
  ∃ (a b : Digest8) (heap : Heap Fp) (input : ByteList),
    ClaimsForOf idxA (tupleWords (digestPair a b)) n.2.1 ∧
    digest32OfDigest8 a = ad ∧ digest32OfDigest8 b = od ∧
    EvalFn source.world entry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b]
      [] (.tuple []) heap ∧
    AggrEnvelope.verify ad od input = 1 ∧ AggrEnvelope.decode input = some s

variable {source : Generic.Source Fp} {entry : String} {n : ByteNode}
  {s : AggrStepWitness}

theorem localExecution_of_eval (hEntry : CompiledAggrEntrySound source entry)
    {a b : Digest8} {heap : Heap Fp}
    (hclaim : ClaimsForOf idxA (tupleWords (digestPair a b)) n.2.1)
    (ev : EvalFn source.world entry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b]
      [] (.tuple []) heap) :
    ∃ s, LocalExecution source entry idxA n (digest32OfDigest8 a) (digest32OfDigest8 b) s := by
  obtain ⟨input, hok⟩ := hEntry ev
  obtain ⟨w, hdec, _⟩ := (AggrEnvelope.verify_accepts _ _ _).mp hok
  exact ⟨w, a, b, heap, input, hclaim, rfl, rfl, ev, hok, hdec⟩

theorem LocalExecution.step (h : LocalExecution source entry idxA n ad od s) :
    BoundClaim idxA n ad od ∧ verifyAggregateStep ad od s = 1 := by
  obtain ⟨a, b, _, input, hc, ha, hb, _, hok, hdec⟩ := h
  obtain ⟨w, hw, _, hv⟩ := (AggrEnvelope.verify_accepts _ _ _).mp hok
  cases hw.symm.trans hdec
  exact ⟨⟨a, b, hc, ha, hb⟩, hv⟩

/-- Node-local PCD relation. Neither a recursive witness nor a statement about
the validity of any of the extracted children enters this definition. -/
def Witnessed (source : Generic.Source Fp) (entry : String)
    (kA kV : Key) (idxA idxV : ℕ) (n : ByteNode) (cs : List ByteNode) : Prop :=
  ∃ ad od s, LocalExecution source entry idxA n ad od s ∧
    Layout kA kV idxA idxV ad s ∧ cs = slotNodes s

private theorem rec0_cases (s : AggrStepWitness) :
    stepHasRecChild0 s = 0 ∨ stepHasRecChild0 s = 1 := by
  unfold stepHasRecChild0
  split_ifs <;> simp

private theorem rec1_cases (s : AggrStepWitness) :
    stepHasRecChild1 s = 0 ∨ stepHasRecChild1 s = 1 := by
  unfold stepHasRecChild1
  split
  · exact Or.inr rfl
  split
  · dsimp only
    cases h : (aggrParseDynamicLink s.outputBytes).bridge <;> simp; tauto
  · split <;> simp

private theorem right_present (h : stepHasRecChild1 s = 1) : 2 ≤ s.shape := by
  by_contra hn
  rcases (show s.shape = 0 ∨ s.shape = 1 by omega) with h0 | h1
  · simp [stepHasRecChild1, h0] at h
  · simp [stepHasRecChild1, h1] at h

/-- Build a tree from one step, requesting exactly the recursive slots. -/
private theorem assemble {P : ChildProofWitness → Prop}
    (hstep : verifyAggregateStep ad od s = 1)
    (huse : ∀ w, StepUsesChild s w → P w)
    (left : stepHasRecChild0 s = 1 → ∃ t,
      verifyAggregateRoot ad (extractRecursiveChildDigest s.child0.claimsBytes) t = 1 ∧
      ∀ w, TreeUsesChild t w → P w)
    (right : stepHasRecChild1 s = 1 → ∃ t,
      verifyAggregateRoot ad (extractRecursiveChildDigest s.child1.claimsBytes) t = 1 ∧
      ∀ w, TreeUsesChild t w → P w) :
    ∃ t, verifyAggregateRoot ad od t = 1 ∧ ∀ w, TreeUsesChild t w → P w := by
  unfold verifyAggregateStep at hstep
  rcases rec0_cases s with h0 | h0 <;> rcases rec1_cases s with h1 | h1
  · refine ⟨.step0 s, ?_, huse⟩
    simp [verifyAggregateRoot, verifyAggregateRootWithFloor, h0, h1, hstep]
  · obtain ⟨t, ht, hu⟩ := right h1
    unfold verifyAggregateRoot at ht
    refine ⟨.step1 s t, ?_, fun w hw => Or.elim hw (huse w) (hu w)⟩
    simp [verifyAggregateRoot, verifyAggregateRootWithFloor, h0, h1, hstep, ht]
  · obtain ⟨t, ht, hu⟩ := left h0
    unfold verifyAggregateRoot at ht
    refine ⟨.step1 s t, ?_, fun w hw => Or.elim hw (huse w) (hu w)⟩
    simp [verifyAggregateRoot, verifyAggregateRootWithFloor, h0, h1, hstep, ht]
  · obtain ⟨t, ht, hu⟩ := left h0
    obtain ⟨t', ht', hu'⟩ := right h1
    unfold verifyAggregateRoot at ht ht'
    refine ⟨.step2 s t t', ?_, fun w hw =>
      Or.elim hw (huse w) (fun h => Or.elim h (hu w) (hu' w))⟩
    simp [verifyAggregateRoot, verifyAggregateRootWithFloor, h0, h1, hstep, ht, ht']

variable {ch : Log ByteAns → ByteNode → List ByteNode} {l : Log ByteAns}
  {n₀ : ByteNode} {d : ℕ}

/-- At the cutoff every reachable node must be a leaf. Truncating a live branch
cannot count as a completed extraction. -/
def Complete (kA kV : Key) (ch : Log ByteAns → ByteNode → List ByteNode)
    (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ) : Prop :=
  ∀ p n, p.length = d → nodeAt ch l n₀ p = some n → IsVmNode kA kV n

private theorem descend {p : List ℕ} {m : ByteNode}
    (hp : nodeAt ch l n₀ p = some n) (hm : m ∈ ch l n) :
    ∃ q : List ℕ, q.length = p.length + 1 ∧ nodeAt ch l n₀ q = some m := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨p ++ [i], by simp, ?_⟩
  induction p generalizing n₀ with
  | nil =>
    cases hp
    simp [nodeAt, hi]
  | cons j p ih =>
    simp only [nodeAt] at hp
    split at hp
    · rename_i c hc
      simpa only [List.cons_append, nodeAt, hc] using ih hp
    · contradiction

private theorem aggr_not_vm (h : IsAggrNode kA kV n) : ¬ IsVmNode kA kV n := by
  intro hv
  cases h.symm.trans hv

/-- Depth induction on PCD paths. Only local execution at each inner node is
required. The output contains the checked tree and concrete leaf paths. -/
theorem extract
    (hroot : IsAggrNode kA kV n₀) (hclaim : BoundClaim idxA n₀ ad od)
    (hwit : ∀ p n, p.length < d → nodeAt ch l n₀ p = some n → IsAggrNode kA kV n →
      Witnessed source entry kA kV idxA idxV n (ch l n))
    (hd : Complete kA kV ch l n₀ d) :
    ∃ t, verifyAggregateRoot ad od t = 1 ∧
      PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l ad t := by
  let P := fun w : ChildProofWitness =>
    ∀ {ap dig}, ChildDigestAccepted 0 ap ad w dig →
      ∃ (p : List ℕ) (n : ByteNode) (dd : Digest8), p.length ≤ d ∧
        nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor8 idxV dd n.2.1 ∧
        digest32OfDigest8 dd = dig
  suffices aux : ∀ (fuel : ℕ) (p : List ℕ) (n : ByteNode) (out : Digest32Words),
      p.length + fuel = d → nodeAt ch l n₀ p = some n → IsAggrNode kA kV n →
      BoundClaim idxA n ad out →
      ∃ t, verifyAggregateRoot ad out t = 1 ∧ ∀ w, TreeUsesChild t w → P w by
    obtain ⟨t, ht, hu⟩ := aux d [] n₀ od (by simp) rfl hroot hclaim
    exact ⟨t, ht, fun {_ w _} h => hu w h⟩
  intro fuel
  induction fuel with
  | zero =>
    intro p m out hlen hp hA _
    exact (aggr_not_vm hA (hd p m hlen hp)).elim
  | succ fuel ih =>
    intro p m out hlen hp hA hbound
    obtain ⟨a, b, s, he, hl, hcs⟩ := hwit p m (by omega) hp hA
    obtain ⟨hbind, hstep⟩ := he.step
    obtain ⟨rfl, rfl⟩ := hbound.unique hbind
    apply assemble hstep
    · intro w hu ap dig hw
      obtain ⟨hm, hvm, dd, hc, hdig⟩ := hl.vm hu hw
      obtain ⟨q, hq, hr⟩ := descend hp (hcs.symm ▸ hm : childNode w ∈ ch l m)
      exact ⟨q, _, dd, by omega, hr, hvm, hc, hdig⟩
    · intro h0
      obtain ⟨ha, hc⟩ := hl.left.recursive h0
      have hm : childNode s.child0 ∈ ch l m := by
        rw [hcs]
        unfold slotNodes
        split <;> simp
      obtain ⟨q, hq, hr⟩ := descend hp hm
      exact ih q _ _ (by omega) hr ha hc
    · intro h1
      have h2 := right_present h1
      obtain ⟨ha, hc⟩ := (hl.right h2).recursive h1
      have hm : childNode s.child1 ∈ ch l m := by
        simp [hcs, slotNodes, Nat.not_lt.mpr h2]
      obtain ⟨q, hq, hr⟩ := descend hp hm
      exact ih q _ _ (by omega) hr ha hc

theorem subtrees_of_verify {t : AggrTreeWitness} (h : verifyAggregateRoot ad od t = 1) :
    SubtreesAccepted ad t := by
  cases verifyAggregateRoot_sound ad h with
  | step0 h0 h1 _ => exact ⟨h0, h1⟩
  | step1Left h0 h1 _ hsub => exact Or.inl ⟨h0, h1, hsub⟩
  | step1Right h0 h1 _ hsub => exact Or.inr ⟨h0, h1, hsub⟩
  | step2 h0 h1 _ ha hb => exact ⟨h0, h1, ha, hb⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.legacy_vm_child_excludes_v7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacy_vm_child_excludes_v7

end Refine.EndToEnd.CompiledIxVMAggrExtract
