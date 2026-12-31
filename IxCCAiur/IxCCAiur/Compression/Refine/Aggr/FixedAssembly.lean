import IxCCAiur.Compression.Refine.Aggr.FixedRangeRoot
import IxCCAiur.Compression.Refine.Range.Assembly64

/-! # Reconstructing the pinned IxVM child from a fixed 64-byte `B2M16` range tree

An accepted tree iterates the shard verifier over exactly the headers in
the root preamble. The root checks use row weights and closure widths from
the populated fixed tables. The byte verifier below consumes those same
charges, along with the unique claim and the proofs in leaf order. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedAssembly

open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Range
open Refine.Aggr.B2M16 (Addr64 AllowedParams64 parseRange64 b2m16Addr b2m16BytesToAddr
  b2m16BytesToAddr_ofBytes b2m16StmtDigest)
open Refine.ProofDes (headersL proofsL countBound)
open Refine.EndToEnd.CompiledIxVMFixedLeaf (public_claim preamble)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)
open FixedRangePolicy (batch)
open private validBytes_encodeU64ListListOnto ofBytes_byteListToUInt8List from
  IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

variable {kb : ByteArray} {tbl : FlatIxvmTables} {ap : AllowedParams64}
  {ad od : Digest32Words} {pre : Preamble} {bs pb : ByteList} {T : RangeTree}

/-- The root's one public claim, encoded in the fixed verifier's wire format. -/
def claimBytes (pre : Preamble) : ByteArray :=
  ⟨(CompressWrapSpec.byteListToUInt8List (encodeClaims (batchClaims pre.headers))).toArray⟩

private theorem wordSize (c : U64List) (t : ByteList) :
    byteListLen (u64ListOnto c t) = 8 * u64ListLen c + byteListLen t := by
  induction c with
  | nil => simp [u64ListOnto, u64ListLen]
  | cons x c ih =>
    rw [u64ListOnto, Wire.byteListLen_u64BytesOnto, ih, u64ListLen]
    omega

private theorem claimRead {c : U64List}
    (wf : ProofDes.ShardHeaderListWf countBound pre.headers)
    (one : batchClaims pre.headers = .cons c .nil) (width : u64ListLen c = 10) :
    (claimBytes pre).size = 96 ∧
    readClaims (ofBytes (claimBytes pre).data.toList) =
      { ok := 1, val := .cons c .nil, rest := .nil } := by
  obtain ⟨hd, mem, row⟩ := mem_batchClaims pre.headers c (by rw [one]; simp [U64ListList.toL])
  have cs := (wf.2 hd mem).2.2.2
  have words := (cs.1.2 c row).2
  have canonical := cs.2 c row
  have bytes : CompressWrapSpec.ValidBytes (encodeClaims (.cons c .nil)) := by
    apply validBytes_encodeU64ListListOnto (xss := .cons c .nil) (t := .nil) _ trivial
    simpa [U64ListList.toL] using words
  have eq : ofBytes (claimBytes pre).data.toList = encodeClaims (.cons c .nil) := by
    simpa [claimBytes, one] using ofBytes_byteListToUInt8List bytes
  constructor
  · change (claimBytes pre).data.size = 96
    rw [← Array.length_toList, ← byteListLen_ofBytes, eq]
    simp [encodeClaims, encodeClaimsBodyOnto, encodeU64ListWithLenOnto, wordSize, width, byteListLen]
  · rw [eq]
    apply readClaims_encode (L := 2 ^ 32) le_rfl (by change 1 < 2 ^ 32; decide)
    have short : ProofDes.U64ListWf (2 ^ 32) c :=
      ⟨by rw [← ProofDes.u64ListLen_eq, width]; decide, words⟩
    simpa [U64ListList.toL] using And.intro short canonical

private theorem proofsL_app (a b : ShardProofList) :
    proofsL (proofsApp a b) = proofsL a ++ proofsL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [proofsApp, proofsL, ih]

private theorem proofWf {dv : Addr64} (ok : T.Accepted64 dv) :
    ∀ q ∈ proofsL T.proofs, ProofDes.ShardProofWf countBound q := by
  induction T with
  | leaf n =>
    change LeafOk64 dv n at ok
    exact ok.wf.2
  | join j l r ihl ihr =>
    rw [RangeTree.Accepted64] at ok
    rw [RangeTree.proofs, proofsL_app]
    intro q mem
    rcases List.mem_append.mp mem with m | m
    · exact ihl ok.2.1 q m
    · exact ihr ok.2.2 q m

/-- Byte strings occurring at the root or in its recursive subtree. -/
def hashed (kb : ByteArray) (bs pb : ByteList) (T : RangeTree) : List ByteList :=
  bs :: ofBytes kb.data.toList :: pb :: T.hashed

private theorem calculations (valid : FixedChild.checkKey kb = true)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (key : ap.ixvmVkAddr = b2m16Addr kb.data.toList)
    (read : readPreambleLax 1 pb = some pre)
    (addr : b2m16BytesToAddr pb = (parseRange64 bs).batchDigest)
    (root : FixedRangeRoot.Verified kb tbl ap od (parseRange64 bs) pre)
    (link : b2m16StmtDigest bs = b2m16StmtDigest T.outBytes)
    (ok : T.Accepted64 ap.ixvmVkAddr)
    (nc : ¬ Collision64 (hashed kb bs pb T)) :
    shardProofListLen T.proofs = shardHeaderListLen pre.headers ∧
    FixedBatch.Calculations kb (batch pre T.proofs) := by
  obtain ⟨_, k, _, dec, checks⟩ := FixedChild.checkKey_spec.mp valid
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at checks
  obtain ⟨pin, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks checks.1.1.1.1.1
  have rel := readSystem_decodeKey kb dec hk
  have pinned : (FixedChild.sys kb).params.pinning = 1 := by
    unfold FixedChild.sys
    rw [rel.1.2.2.2.2.2.2.2, pin]
    rfl
  have sub : ∀ x ∈ T.hashed, x ∈ hashed kb bs pb T := by
    intro x hx
    simp [hashed, hx]
  have mem : T.outBytes ∈ T.hashed := by
    cases T <;> simp [RangeTree.outBytes, RangeTree.hashed]
  have eq : bs = T.outBytes :=
    eq_of_noCollision64 nc (by simp [hashed]) (sub _ mem) (b2m16StmtDigest_hash link)
  subst bs
  have preRead : readPreambleLax (FixedChild.sys kb).params.pinning pb = some pre := by
    rwa [pinned]
  obtain ⟨_, covers⟩ := tree_covers64 (kb := ofBytes kb.data.toList) (pb := pb)
    (dV := ap.ixvmVkAddr) nc (by simp [hashed]) (by simp [hashed])
    ((b2m16BytesToAddr_ofBytes kb.data.toList).trans key.symm) preRead T ok sub addr
  have cov : ∀ acc : ExtGl, OutCong (verifyShardsWithFloor 1 (FixedChild.sys kb)
      pre.headers T.proofs pre.pinned 0 (bchOf (FixedChild.sys kb) pre).input
      (bchOf (FixedChild.sys kb) pre).lch (bchOf (FixedChild.sys kb) pre).fch
      (bchOf (FixedChild.sys kb) pre).z0 acc)
      { ok := 1, lastAcc := extAdd acc (parseRange64 T.outBytes).residual } := by
    intro acc
    have c := covers .nil acc
    rw [root.lo, root.hi, proofsApp_nil] at c
    simp only [shardLoop, shardHeaderListDrop_len, shardHeaderListDrop, openedRoundDrop,
      verifyShardsWithFloor] at c
    exact c
  obtain ⟨len, msgs, accepted, zero⟩ := root_balance
    (S := FixedChild.sys kb) (H := pre.headers) (P := T.proofs) (pin := pre.pinned)
    (M := pre.messages) (b := bchOf (FixedChild.sys kb) pre)
    (r := (parseRange64 T.outBytes).residual) cov root.messages root.zero
  exact ⟨len, root.policy.budget, root.challenges, msgs, accepted, zero⟩

/-- Preserve the concrete assembled batch and its encoded size so the stream
limit refers to the proofs actually recovered from the recursive leaves. -/
theorem assemble (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1) (klen : kb.size < 2 ^ 40)
    (key : ap.ixvmVkAddr = b2m16Addr kb.data.toList)
    (read : readPreambleLax 1 pb = some pre)
    (addr : b2m16BytesToAddr pb = (parseRange64 bs).batchDigest)
    (root : FixedRangeRoot.Verified kb tbl ap od (parseRange64 bs) pre)
    (link : b2m16StmtDigest bs = b2m16StmtDigest T.outBytes)
    (ok : T.Accepted64 ap.ixvmVkAddr)
    (nc : ¬ Collision64 (hashed kb bs pb T)) :
    let B := batch pre T.proofs
    let c := claimBytes pre
    FixedBatch.ReadFacts c B ∧
    (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
    (ProofDes.szBatch 1 B < 2 ^ 40 →
      let p := FixedBatch.encoded B
      verifyBatchBytesPinnedWeak kb c p = true ∧
      ∃ d : Digest8, ClaimsFor8 ap.verifyIdx d c ∧ od = digest32OfDigest8 d ∧
        batchClaimsFp (pinnedBatchOf p).batch.preamble = [claimFp8 ap.verifyIdx d]) := by
  obtain ⟨len, steps⟩ := calculations valid hk key read addr root link ok nc
  obtain ⟨hh, hm, hp⟩ := readPreambleLax_wf read
  have short : (proofsL T.proofs).length < countBound := by
    rw [← StarkVerifier.shardProofListLen_eq, len, StarkVerifier.shardHeaderListLen_eq]
    exact hh.1
  obtain ⟨row, one, width, channel, entry, digest⟩ := root.claim
  obtain ⟨size, parsed⟩ := claimRead (pre := pre) hh one width
  have claim : FixedChild.claims (claimBytes pre) = .cons row .nil := by
    unfold FixedChild.claims
    rw [parsed]
  have facts : FixedBatch.ReadFacts (claimBytes pre) (batch pre T.proofs) := by
    refine ⟨size, ⟨row, claim, width⟩, ⟨hh, hm, ⟨short, proofWf ok⟩, hp⟩, ?_,
      root.policy.nonempty, root.policy.count, len, root.policy.pairs, ?_⟩
    · rw [parsed]
    · change assertSameClaims (batchClaims pre.headers) (FixedChild.claims (claimBytes pre)) = 1
      rw [one, claim, assertSameClaims_self]
  have encoded := FixedBatch.canonical_size (FixedBatch.canonical valid hk facts steps).1
  refine ⟨facts, encoded, fun small => ?_⟩
  have plen : (FixedBatch.encoded (batch pre T.proofs)).size < 2 ^ 40 := by rwa [encoded]
  have weak := FixedBatch.pinned valid hk facts steps table (root.policy.table T.proofs) klen plen
  have run := FixedBatch.run valid hk facts steps klen plen
  have eq : (aggrOnlyClaim (FixedChild.claims (claimBytes pre))).claim = row := by
    simp only [claim, aggrOnlyClaim]
  obtain ⟨d, hc, hd⟩ := public_claim (idx := ap.verifyIdx) run
    (by rwa [eq]) (by rwa [eq])
  rw [eq] at hd
  exact ⟨weak, d, hc, digest.symm.trans hd.symm, preamble run hc⟩

/-- The fixed root and its accepted subtree give a pinned IxVM child at
the root's output digest, or a collision among the hashed inputs. -/
theorem result (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1) (klen : kb.size < 2 ^ 40)
    (key : ap.ixvmVkAddr = b2m16Addr kb.data.toList)
    (read : readPreambleLax 1 pb = some pre)
    (addr : b2m16BytesToAddr pb = (parseRange64 bs).batchDigest)
    (root : FixedRangeRoot.Verified kb tbl ap od (parseRange64 bs) pre)
    (link : b2m16StmtDigest bs = b2m16StmtDigest T.outBytes)
    (ok : T.Accepted64 ap.ixvmVkAddr) :
    Collision64 (hashed kb bs pb T) ∨ FixedParent.Child kb ap ad false od := by
  by_cases nc : Collision64 (hashed kb bs pb T)
  · exact Or.inl nc
  exact Or.inr ⟨key, claimBytes pre, batch pre T.proofs,
    assemble valid table hk klen key read addr root link ok nc⟩

/-- info: 'Refine.Aggr.FixedAssembly.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assemble

/-- info: 'Refine.Aggr.FixedAssembly.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedAssembly
