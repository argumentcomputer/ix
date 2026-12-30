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
open IxCCAiur.IxVM.CompiledChain (rootChecksFields8B VerifiedIxVMProgramFields8BoundedWithCap)
open Refine.Outer (OuterMirrorLenientHolds outerVerify_source_sound_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract Refine.EndToEnd.CompiledIxVMAggrExtract
open private Refine.EndToEnd.CompiledIxVMOuterExtract.keyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

universe u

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

/-- The actual extracted node, with a full recursive tree whenever the depth
bound covers it. The inner claim is decoded from this same node. -/
def Result (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (kA kV : Key) (idxA idxV : Nat) (Valid : Log ByteAns → OuterExtractNode → Prop)
    (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode)
    (ko : Digest) (cp : ByteArray × ByteArray) (d : ℕ) (l : Log ByteAns) : Prop :=
  ∃ m, ch l (.outer ko cp) = [.inner m] ∧ Valid l (.inner m) ∧
    OuterCompactStepWitnessed pre cp m ∧
    (IsAggrNode kA kV m →
      (∃ ad od, BoundClaim idxA m ad od) ∧
      (Complete kA kV (projectInnerCh ch) l m d →
        Extracted hΩ kA kV idxA idxV (projectInnerCh ch) l m d))

theorem result_of_levels (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {source : Generic.Source Fp} {entry : String} {kA kV : Key} {idxA idxV : Nat}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {d : Nat} {l : Log ByteAns}
    (hall : ∀ p n, p.length ≤ 1 + d → nodeAt ch l (.outer ko cp) p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → OuterExtractLeaf kA kV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n)
    (hwit : ∀ l' n, Valid l' n → ¬ OuterExtractLeaf kA kV n →
      LocalStep pre source entry kA kV idxA idxV n (ch l' n)) :
    Result hΩ pre kA kV idxA idxV Valid ch ko cp d l := by
  obtain ⟨m, hm, hstep⟩ := hwit l (.outer ko cp) (hall [] _ (by simp) rfl) (by simp [OuterExtractLeaf])
  have hv : ∀ p n, p.length ≤ d → nodeAt (projectInnerCh ch) l m p = some n →
      Valid l (.inner n) := by
    intro p n hp hn
    obtain ⟨q, hq, hnode⟩ := lift_path hn
    refine hall (0 :: q) _ (by simp; omega) ?_
    simp only [nodeAt, hm, List.getElem?_cons_zero]
    exact hnode
  have ha : ∀ p n, p.length ≤ d → nodeAt (projectInnerCh ch) l m p = some n →
      IsAggrNode kA kV n → Witnessed source entry kA kV idxA idxV n (projectInnerCh ch l n) := by
    intro p n hp hn hag
    have hnl : ¬ IsVmNode kA kV n := fun h => by cases hag.symm.trans h
    obtain ⟨ns, hns, hw⟩ := hwit l (.inner n) (hv p n hp hn) hnl hag
    unfold projectInnerCh
    rw [hns]
    simpa using witnessed_of_step hw
  refine ⟨m, hm, hv [] m (by simp) rfl, hstep, fun hag => ?_⟩
  obtain ⟨ad, od, _, he, _⟩ := ha [] m (by simp) rfl hag
  refine ⟨⟨ad, od, he.step.1⟩, fun hd => ?_⟩
  obtain ⟨t, ht, hpaths⟩ := CompiledIxVMAggrExtract.extract hag he.step.1
    (fun p n hp => ha p n hp.le) hd
  refine ⟨ad, od, t, he.step.1, ht, subtrees_of_verify ht, hpaths, ?_⟩
  intro ap w dig hu hw
  obtain ⟨p, n, dd, hp, hn, hvm, hc, hdig⟩ := hpaths hu hw
  have hvalid : CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
    hleaf l (.inner n) (hv p n hp hn) hvm
  exact ⟨dd, hdig, hvalid hvm dd hc⟩

/-- Recover the exact inner VK and claim, or exhibit a second preimage against
one of those two particular strings. The statement for the actual extracted
tree in `Result` does not depend on excluding this second preimage. -/
theorem Result.known_target {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {kA kV : Key} {idxA idxV : Nat} {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {d : Nat} {l : Log ByteAns}
    (h : Result hΩ pre kA kV idxA idxV Valid ch ko cp d l)
    {rA : Digest} (hkey : kA.preprocessedCommit = some #[rA])
    {cb : ByteArray} (hlen : cb.size < 2 ^ 35)
    (hcl : batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
         List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure cb)))]) :
    (∃ m, ch l (.outer ko cp) = [.inner m] ∧ m.1 = encodeKey kA ∧ m.2.1 = cb ∧
      IsAggrNode kA kV m ∧ (∃ ad od, BoundClaim idxA m ad od) ∧
      (Complete kA kV (projectInnerCh ch) l m d →
        Extracted hΩ kA kV idxA idxV (projectInnerCh ch) l m d)) ∨
    (∃ x, x ≠ encodeKey kA ∧
      _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
    (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb) := by
  obtain ⟨m, hm, _, hstep, htree⟩ := h
  rcases outerCompactStepWitnessed_knownTarget hstep hlen hcl with ⟨hk, hc, _⟩ | hcol
  · have ha := (isAggrNode_of_eq_encodeKey (kV := kV) (n := m) hkey hk).1
    exact Or.inl ⟨m, hm, hk, hc, ha, htree ha⟩
  · exact Or.inr hcol

open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.Wire (ZkKey encodeZkKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Refine.Outer (outerVerify_zk_source_sound_bits_123_7_closed)
open private Refine.EndToEnd.CompiledIxVMOuterExtract.zkKeyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

/-- Single transparent proof, with the per-chip leaf bridge and one knowledge charge for each level. -/
theorem transparent_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {source : Generic.Source Fp} {entry : String} {kA : Key} {idxA : Nat}
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert)
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
        OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    ∀ (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
      (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns),
      let R := outerExtractRecSystem specO hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest OuterExtractNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specO.setupO R Class
        (OuterExtractLeaf kA kV)
        (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
        (LocalStep preambleOf source entry kA kV idxA idxV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (output : A → ByteArray × ByteArray),
        Class A (fun ko => adv (specO.vkBytesO ko)) (fun p => .outer p.1 (output p.2)) →
        ∀ d : ℕ,
        let workO : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → OuterExtractNode → Prop)
          (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode),
          (∀ l n, Valid l n → ¬ OuterExtractLeaf kA kV n →
            LocalStep preambleOf source entry kA kV idxA idxV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ OuterExtractLeaf kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ Result hΩ preambleOf kA kV idxA idxV Valid ch out.1.1 (output out.1.2) d l)
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) []
          p ≤ workO / 2 ^ 124 + ∑ k : Fin (1 + d), κ k Q := by
  intro TV NTO NO preambleOf
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  refine ⟨vO, hvO, ?_⟩
  intro specO children calls R Class κ hCK A adv Q WO hQ hWO output hCl d workO
  have hdecO : ∀ e, decodeKey (encodeKey (keyWith keyO e)) = some (keyWith keyO e) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwO)
      (Refine.EndToEnd.CompiledIxVMOuterExtract.keyWith_check_of_root hrootO hckO default)
  have hsysO' : ∀ e, (keyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesUnpinnedBase.toSystem_keyWith hsysO hrootO
  have hOuter124 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / 2 ^ 124 := by
    have hraw := hSound A adv Q WO hQ hWO output
    have hcap : prob (fun out l =>
        specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => specO.attemptO p.1 (output p.2))) [] ≤
      min 1 (tightBound 1 NTO NO
        (Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32) Q WO) :=
      le_min (prob_le_one _ _ _) hraw
    exact hcap.trans (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q WO)
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn =>
      exact fun hvm dd hc => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (hsound (hH hvm dd hc))
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerTransparent_outcome_accepts_implies_true hdecO hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun valid children' n _ l => match n with
        | .outer ko cp => ¬ Result hΩ preambleOf kA kV idxA idxV valid children' ko cp d l
        | .inner _ => False)
      (1 + d)
      (fun _ _ _ n hall hleaf hwit _ => by
        cases n with
        | outer ko cp => exact fun h => h (result_of_levels hΩ hall hleaf hwit)
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter124 hAccTrue
  exact ⟨Valid, ch, hW, hG, hL, hProb⟩

/-- Single zk proof, with the per-chip leaf bridge and one knowledge charge for each level. -/
theorem zk_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {source : Generic.Source Fp} {entry : String} {kA : Key} {idxA : Nat}
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert)
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble
  ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    ∀ (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
      (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns),
      let R := outerExtractRecSystem specO hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest OuterExtractNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specO.setupO R Class
        (OuterExtractLeaf kA kV)
        (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
        (LocalStep preambleOf source entry kA kV idxA idxV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ (output : A → ByteArray × ByteArray),
        Class A (fun ko => adv (specO.vkBytesO ko)) (fun p => .outer p.1 (output p.2)) →
        ∀ d : ℕ,
        let workO : ℝ := (((NTO + Q) + (NTO + NO) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → OuterExtractNode → Prop)
          (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode),
          (∀ l n, Valid l n → ¬ OuterExtractLeaf kA kV n →
            LocalStep preambleOf source entry kA kV idxA idxV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ OuterExtractLeaf kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ Result hΩ preambleOf kA kV idxA idxV Valid ch out.1.1 (output out.1.2) d l)
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin (1 + d), κ k Q := by
  intro TV NTO NO preambleOf
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  refine ⟨vO, hvO, ?_⟩
  intro specO children calls R Class κ hCK A adv Q hQ output hCl d workO
  have hckDef : (KeygenZk.zkKeyWith keyO default).check = true :=
    Refine.EndToEnd.CompiledIxVMOuterExtract.zkKeyWith_check_of_root hrootO hckO default
  have hsysO' : ∀ e, (KeygenZk.zkKeyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesZkSingleImported.toSystem_zkKeyWith hsysO hrootO
  have hOuter1237 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hSound A adv Q hQ output
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn =>
      exact fun hvm dd hc => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (hsound (hH hvm dd hc))
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerZk_outcome_accepts_implies_true hwO hrwO hmlO hckDef hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun valid children' n _ l => match n with
        | .outer ko cp => ¬ Result hΩ preambleOf kA kV idxA idxV valid children' ko cp d l
        | .inner _ => False)
      (1 + d)
      (fun _ _ _ n hall hleaf hwit _ => by
        cases n with
        | outer ko cp => exact fun h => h (result_of_levels hΩ hall hleaf hwit)
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter1237 hAccTrue
  exact ⟨Valid, ch, hW, hG, hL, hProb⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layout_of_accepted

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localExecution_of_checkedBatch

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Result.known_target

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zk_perChip

end Refine.EndToEnd.CompiledIxVMOuterAggrExtract
