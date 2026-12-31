import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExtract

/-! # Single outer proof to a checked compiled aggregation tree

Use the outer-only ROM experiment. The adversary returns a single proof, and
the recursive knowledge assumption supplies a local execution for each
aggregation node. On complete whole-batch trees the result contains a checked
recursive witness and the compiled leaf conclusions. No root semantic facts
or inner validity assumptions are used.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterAggrExtract

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey compactSingleOf)
open Ix.Cert.MultiStark Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B VerifiedIxVMProgramFields16BoundedWithCap)
open Refine.Outer (OuterMirrorLenientHolds outerVerify_source_sound_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract Refine.EndToEnd.CompiledIxVMAggrExtract
open private Refine.EndToEnd.CompiledIxVMOuterExtract.keyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

open Ix.Cert.IxVMBridge (Digest8)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink CheckedBatch unit_call)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)

/-- The native statement uses the node's claims and the messages in its proof.
A checked compiled batch yields a decoded execution bound to those same claims.
The key family and child-slot checks remain separate from the entry refinement. -/
theorem localExecution_of_checkedBatch
    {source : Generic.Source Fp} {entry : String} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
    (link : DigestLink source entry kA sysA TA idxA) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    {n : ByteNode} {a b : Digest8}
    (batch : CheckedBatch kA sysA TA idxA a b (byteStmt Pinned.proofMessagesBytes n)) :
    ∃ s, LocalExecution source entry idxA n (digest32OfDigest8 a) (digest32OfDigest8 b) s := by
  obtain ⟨heap, ev⟩ := unit_call link unit batch
  exact localExecution_of_eval hEntry batch.claims ev

open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec
open WireBridge (ofBytes U64ListRel ClaimsRel glValBytes_of_rel readClaims_decodeClaims)

private def fieldWords (c : U64List) (n : Nat) : List Fp :=
  List.ofFn fun i : Fin n => (aggrClaimField c i.val : Fp)

private theorem fieldWords_rel {c : U64List} {xs : List Goldilocks} (h : U64ListRel c xs) :
    xs.map baseToFp = fieldWords c (u64ListLen c) := by
  induction c generalizing xs with
  | nil => cases xs with
    | nil => simp [fieldWords, u64ListLen]
    | cons => contradiction
  | cons x c ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      rw [List.map_cons, ih h.2]
      unfold fieldWords
      rw [u64ListLen, Nat.add_comm, List.ofFn_succ]
      refine congrArg₂ List.cons ?_ ?_
      · change (a.toNat : Fp) = (glValBytes x : Fp)
        rw [glValBytes_of_rel h.1]
      · rfl

private theorem ofBytes_roundtrip {xs : ByteList} (h : ValidBytes xs) :
    ofBytes (byteListToByteArray xs).data.toList = xs := by
  simp only [byteListToByteArray, List.toList_toArray]
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [byteListToUInt8List, ofBytes, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h.1, ih h.2]

private theorem claim_row {w : ChildProofWitness} {c : U64List}
    (hw : PureVerifiedChild w) (hc : (readClaims w.claimsBytes).val = .cons c .nil) :
    ∃ r, Wire.decodeClaims (childNode w).2.1 = some #[r] ∧
      r.toList.map baseToFp = fieldWords c (u64ListLen c) := by
  have hr := ofBytes_roundtrip hw.accepted.valid_claimsBytes
  obtain ⟨cs, hdec, hrel⟩ := readClaims_decodeClaims (byteListToByteArray w.claimsBytes)
    (by rw [hr]; exact hw.accepted.claims_ok)
  rw [hr, hc] at hrel
  rcases cs with ⟨_ | ⟨r, _ | ⟨r', rs⟩⟩⟩
  · contradiction
  · exact ⟨r, hdec, fieldWords_rel hrel.1⟩
  · exact False.elim hrel.2

private def claimDigest (c : U64List) (i : Nat) : Digest8 :=
  fun j => (aggrClaimField c (i + j.val) : Fp)

private theorem claimDigest_spec (c : U64List) (i : Nat) :
    digest32OfDigest8 (claimDigest c i) = aggrClaimDigest c i := by
  have e (j : Nat) : ((aggrClaimField c j : Nat) : Fp).val = aggrClaimField c j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    unfold aggrClaimField
    rw [glValBytes_eq_mod]
    exact Nat.mod_lt _ (by decide : 0 < glPrime)
  simp only [digest32OfDigest8, claimDigest, e]
  rfl

/-- The child verifier checks the 10-word claim and entry index. The native
decoder therefore recovers precisely its 8-word IxVM digest. -/
theorem vmSlot_of_accepted {ap : AllowedParams} {ad dig : Digest32Words}
    {w : ChildProofWitness} {kA kV : Key} {idxA idxV : Nat}
    (h : ChildDigestAccepted 0 ap ad w dig) (hnode : IsVmNode kA kV (childNode w))
    (hidx : ap.verifyIdx = idxV) : Slot kA kV idxA idxV ad 0 w := by
  obtain ⟨c, hc, hch, hv, _⟩ := h.single_claim
  obtain ⟨hlen, hi, _⟩ := hv rfl
  obtain ⟨r, hr, he⟩ := claim_row h.child hc
  refine ⟨h.child.accepted.valid_keyBytes, h.child.accepted.valid_claimsBytes,
    h.child.accepted.valid_proofBytes, ?_⟩
  simp only [hc, aggrOnlyClaim, Nat.zero_ne_one, ↓reduceIte]
  refine ⟨hnode, claimDigest c 2, ⟨r, hr, ?_⟩, claimDigest_spec _ _⟩
  rw [he, hlen]
  change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) :: List.ofFn (claimDigest c 2) = _
  rw [hch, hi, hidx, Nat.cast_one]
  rfl

/-- The recursive verifier checks both digest slices and the entry index.
The 18-word native claim binds the same allowed digest and recursive output. -/
theorem aggrSlot_of_accepted {ap : AllowedParams} {ad dig : Digest32Words}
    {w : ChildProofWitness} {kA kV : Key} {idxA idxV : Nat}
    (h : ChildDigestAccepted 1 ap ad w dig) (hnode : IsAggrNode kA kV (childNode w))
    (hidx : ap.aggrIdx = idxA) : Slot kA kV idxA idxV ad 1 w := by
  obtain ⟨c, hc, hch, _, ha⟩ := h.single_claim
  obtain ⟨hlen, hi, had, _⟩ := ha (by decide)
  obtain ⟨r, hr, he⟩ := claim_row h.child hc
  refine ⟨h.child.accepted.valid_keyBytes, h.child.accepted.valid_claimsBytes,
    h.child.accepted.valid_proofBytes, ?_⟩
  simp only [hc, aggrOnlyClaim, ↓reduceIte]
  refine ⟨hlen, hnode, claimDigest c 2, claimDigest c 10, ⟨r, hr, ?_⟩,
    (claimDigest_spec _ _).trans had, ?_⟩
  · rw [he, hlen, claimFpOf_digestPair]
    change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) ::
      (List.ofFn (claimDigest c 2) ++ List.ofFn (claimDigest c 10)) = _
    rw [hch, hi, hidx, Nat.cast_one]
  · simp [extractRecursiveChildDigest, h.child.accepted.claims_ok, hc, aggrOnlyClaim, claimDigest_spec]

private def VerifiedSlot (ap : AllowedParams) (ad : Digest32Words)
    (kind : Nat) (w : ChildProofWitness) : Prop :=
  (kind = 0 ∨ kind = 1) ∧ ∃ dig, ChildDigestAccepted kind ap ad w dig

set_option maxHeartbeats 1200000 in
private theorem accepted_slots {ad od : Digest32Words} {s : AggrStepWitness}
    (h : AggregateStepAccepted ad od s)
    (whole : s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18) :
    let ap := (parseAllowedBlob ad s.allowedBytes).val
    VerifiedSlot ap ad (stepHasRecChild0 s) s.child0 ∧
    (2 ≤ s.shape → VerifiedSlot ap ad (stepHasRecChild1 s) s.child1) := by
  have hp := h.shape_post
  have ht := h.shape_lt_19
  by_cases h18 : s.shape = 18
  · simp only [h18] at hp
    obtain ⟨hk0, hk1, c0, c1, _⟩ := verifyShapeDischargeEval_mode_isolation hp.1
    have hl : stepHasRecChild0 s = s.auxKind0 := by
      rcases hk0 with h0 | h0 <;> simp [stepHasRecChild0, h18, h0]
    have hr : stepHasRecChild1 s = s.auxKind1 := by
      rcases hk1 with h1 | h1 <;> simp [stepHasRecChild1, h18, h1]
    rw [hl, hr]
    exact ⟨⟨hk0, _, c0⟩, fun _ => ⟨hk1, _, c1⟩⟩
  interval_cases hs : s.shape <;> first
    | omega
    | simp [stepHasRecChild0, stepHasRecChild1, hs, VerifiedSlot]
      first
      | exact ⟨_, hp⟩
      | exact ⟨⟨_, hp.2.1⟩, _, hp.2.2⟩
      | exact ⟨⟨_, hp.2.1⟩, _, hp.2.2.1⟩

/-- The key family is separate from the claims decoder. -/
def SlotKey (kA kV : Key) (kind : Nat) (w : ChildProofWitness) : Prop :=
  if kind = 1 then IsAggrNode kA kV (childNode w) else IsVmNode kA kV (childNode w)

/-- Remaining local checks on the allowed program and the active child keys. -/
structure KeyChecks (kA kV : Key) (idxA idxV : Nat) (ad : Digest32Words)
    (s : AggrStepWitness) : Prop where
  whole : s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18
  idxA_eq : (parseAllowedBlob ad s.allowedBytes).val.aggrIdx = idxA
  idxV_eq : (parseAllowedBlob ad s.allowedBytes).val.verifyIdx = idxV
  left : SlotKey kA kV (stepHasRecChild0 s) s.child0
  right : 2 ≤ s.shape → SlotKey kA kV (stepHasRecChild1 s) s.child1

/-- Every accepted whole-batch step supplies the complete layout once the
allowed entry indices and the key families of its occupied slots agree. -/
theorem layout_of_accepted {kA kV : Key} {idxA idxV : Nat}
    {ad od : Digest32Words} {s : AggrStepWitness}
    (h : verifyAggregateStep ad od s = 1) (hk : KeyChecks kA kV idxA idxV ad s) :
    Layout kA kV idxA idxV ad s := by
  have slot {kind : Nat} {w : ChildProofWitness}
      (hv : VerifiedSlot (parseAllowedBlob ad s.allowedBytes).val ad kind w)
      (hkey : SlotKey kA kV kind w) : Slot kA kV idxA idxV ad kind w := by
    obtain ⟨hknd, dig, hd⟩ := hv
    rcases hknd with rfl | rfl
    · exact vmSlot_of_accepted hd hkey hk.idxV_eq
    · exact aggrSlot_of_accepted hd hkey hk.idxA_eq
  obtain ⟨l, r⟩ := accepted_slots (verifyAggregateStep_sound h) hk.whole
  exact ⟨hk.whole, slot l hk.left, fun hr => slot (r hr) (hk.right hr)⟩

def PinnedStep (source : Generic.Source Fp) (entry : String)
    (kA kV : Key) (idxA idxV : Nat) (n : ByteNode) (cs : List ByteNode) : Prop :=
  ∃ ad od s, LocalExecution source entry idxA n ad od s ∧
    KeyChecks kA kV idxA idxV ad s ∧ cs = slotNodes s

private theorem witnessed_of_step {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {idxA idxV : Nat} {n : ByteNode} {cs : List ByteNode}
    (h : PinnedStep source entry kA kV idxA idxV n cs) :
    Witnessed source entry kA kV idxA idxV n cs := by
  obtain ⟨ad, od, s, he, hk, hcs⟩ := h
  exact ⟨ad, od, s, he, layout_of_accepted he.step.2 hk, hcs⟩

/-- The outer step is the ordinary compact step. An aggregation node must
supply its own claims-bound execution with exactly its decoded children. -/
def LocalStep (pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (source : Generic.Source Fp) (entry : String) (kA kV : Key) (idxA idxV : Nat) :
    OuterExtractNode → List OuterExtractNode → Prop
  | .outer _ cp, cs => ∃ m, cs = [.inner m] ∧ OuterCompactStepWitnessed pre cp m
  | .inner m, cs => IsAggrNode kA kV m → ∃ ns,
      cs = ns.map OuterExtractNode.inner ∧ PinnedStep source entry kA kV idxA idxV m ns

/-- Filtering may change indices, but it preserves path lengths. This does not
require extracting an execution at an unrelated or malformed key. -/
private theorem lift_path {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {l : Log ByteAns} {m n : ByteNode} {p : List Nat}
    (h : nodeAt (projectInnerCh ch) l m p = some n) :
    ∃ q : List Nat, q.length = p.length ∧ nodeAt ch l (.inner m) q = some (.inner n) := by
  induction p generalizing m with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons i p ih =>
    rw [nodeAt] at h
    split at h
    · rename_i m' hm
      have hmem := List.mem_of_getElem? hm
      obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hmem
      cases c with
      | outer => contradiction
      | inner b =>
        cases he
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
        obtain ⟨q, hq, hnode⟩ := ih h
        exact ⟨j :: q, by simp [hq], by rw [nodeAt, hj]; exact hnode⟩
    · contradiction

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layout_of_accepted

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localExecution_of_checkedBatch

end Refine.EndToEnd.CompiledIxVMOuterAggrExtract
