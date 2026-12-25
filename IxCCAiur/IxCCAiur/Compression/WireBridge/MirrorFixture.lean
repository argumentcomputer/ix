import Lean.Elab.Term
import IxCCAiur.Compression.WireBridge.MirrorClosed

/-! # The hypotheses of `verifyBatchBytesPinned_of_mirrorRunnable` on real batches (`WireBridge.MirrorFixture`)

The pinned batches `grouped_prep` (one shard, a fixed table), `memseg_two_shard` (two shards, one
`MEMSEG` closure pair, no fixed table) and `prep_first` (one shard, a fixed table first) of
`Tests/Fixtures/MultiStark` are honest proofs written by `multi-stark` under keys that pass
`Pinned.keyOk`. On each of them, checked by evaluation when the module is elaborated (`#guard`):

* CertiFRI's pinned verifier `Pinned.verifyBatchBytesPinned` accepts;
* the mirror's root verifier `verifyRootBytesWithFloor 1` accepts at zero reserved words and the
  statement digest of the key and claims bytes, and the recursion entry's mirror
  `verifyMultiStarkProofPure` accepts at the packed BLAKE3 digests of the key and claims bytes;
* `decodeKey` decodes the key and the key passes `Pinned.keyOk`;
* `mirrorRunnableFullB`, a Boolean form of `MirrorRunnableFull` (`mirrorRunnableFull_of_b`), holds:
  the batch and the system decode, the mirror and CertiFRI read the same number of shards, and
  every conjunct of `MirrorRunnableFullAt` holds at every shard.

So every hypothesis of `verifyBatchBytesPinned_of_mirrorRunnable` (and of
`verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable`) holds jointly on these three honest
batches. The guards evaluate BLAKE3 over the proof bytes, which `decide` cannot reduce at these
sizes; `mirrorRunnableFull_of_b` is what makes the evaluated Boolean the hypothesis.
-/

set_option autoImplicit false

namespace WireBridge.MirrorFixture

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The runnable checks as one Boolean -/

/-- `RunnableShard`, `MirrorPcsShard` and `MirrorInputShard` of shard `i` as one Boolean. -/
def shardBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide ((challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
      ≤ 1024 * 2 ^ 64)
    && Stark.shapeOkWith qlog S P
    && zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1
    && tensorCapOk S.fri (claimShape (shardClaims k S a i P))
    && proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof
    && shardMirrorShapeOk m p
    && pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    && witnessBytesOk p.openingProof
    && pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof
    && inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof
    && openedBytesOk p.openingProof

/-- `MirrorRunnableFullAt` as one Boolean: the batch-level checks, equal shard counts, and
`shardB` at every shard. -/
def fullAtBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Bool :=
  preambleClaimsOk k a.batch.preamble
    && decide ((challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide ((challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardBQ qlog k m S mb a i p P
      | _, _ => false

/-- `shardBQ` with the shipped shape check. -/
abbrev shardB := shardBQ Stark.quotientLog

/-- `fullAtBQ` with the shipped shape check. -/
abbrev fullAtB := fullAtBQ Stark.quotientLog

/-- `MirrorRunnableFull` as one Boolean, false when the batch or the system does not decode. -/
def mirrorRunnableFullBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    fullAtBQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- `mirrorRunnableFullBQ` with the shipped shape check. -/
abbrev mirrorRunnableFullB := mirrorRunnableFullBQ Stark.quotientLog

theorem fullAt_of_b {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} (h : fullAtBQ qlog k m S mb a = true) :
    MirrorRunnableFullAtQ qlog k m S mb a := by
  simp only [fullAtBQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hcl, hfs⟩, hps⟩, -⟩, hall⟩ := h
  have hsh : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      shardBQ qlog k m S mb a i p P = true := by
    intro i p P hp hP
    have hi := hall i (List.getElem?_eq_some_iff.mp hp).1
    rw [hp, hP] at hi
    exact hi
  have hs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      RunnableShardQ qlog k m S a i p P ∧ MirrorPcsShard k m S mb a i p P ∧
        MirrorInputShard k m S mb a i p P := by
    intro i p P hp hP
    have h := hsh i p P hp hP
    simp only [shardBQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hz⟩, hpp⟩, htc⟩, hlay⟩, hms⟩, hpl⟩, hwb⟩, hpb⟩, hin⟩,
      hob⟩ := h
    exact ⟨⟨hbuf, hshape, hz, hpp, htc, hlay, hms⟩, ⟨hpl, hwb, hpb⟩, ⟨hin, hob⟩⟩
  exact ⟨⟨⟨hcl, hfs, hps, fun i p P hp hP => (hs i p P hp hP).1⟩,
    fun i p P hp hP => (hs i p P hp hP).2.1⟩, fun i p P hp hP => (hs i p P hp hP).2.2⟩

/-- **The Boolean form is sound**: `mirrorRunnableFullB` gives `MirrorRunnableFull`. -/
theorem mirrorRunnableFull_of_b {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb pb : ByteArray}
    {k : Key} (h : mirrorRunnableFullBQ qlog kb pb k = true) :
    MirrorRunnableFullQ qlog kb pb k := by
  intro a S ha hS
  simp only [mirrorRunnableFullBQ, ha, hS] at h
  exact fullAt_of_b h

/-! ## The fixtures -/

/-- The bytes whose codes are the characters of `s`, each below `256`. -/
def ofCharCodes (s : String) : ByteArray :=
  ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

open Lean Elab Term in
/-- `include_bytes "path"`: the contents of the file at `path`, relative to the source file,
read when the term is elaborated. -/
elab "include_bytes " path:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some dir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute the directory of `{ctx.fileName}`"
  let rel := dir / path.getString
  let fp ← if (← rel.pathExists) then pure rel else do
    let mut tail := path.getString
    while tail.startsWith "../" do
      tail := (tail.drop 3).toString
    let mut cur ← IO.currentDir
    let mut found : Option System.FilePath := none
    for _ in [:8] do
      let cand := cur / tail
      if (← cand.pathExists) then
        found := some cand
        break
      match cur.parent with
      | some p => cur := p
      | none => break
    pure (found.getD rel)
  let bytes ← IO.FS.readBinFile fp
  let s := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  return Lean.mkApp (Lean.mkConst ``ofCharCodes) (Lean.mkStrLit s)

/-- A key, expected claims and a batch proof. -/
structure Fixture where
  key : ByteArray
  claims : ByteArray
  proof : ByteArray

def groupedPrep : Fixture where
  key := include_bytes "../../../../Tests/Fixtures/MultiStark/system.bin"
  claims := include_bytes "../../../../Tests/Fixtures/MultiStark/claims.bin"
  proof := include_bytes "../../../../Tests/Fixtures/MultiStark/proof.bin"

def memsegTwoShard : Fixture where
  key := include_bytes "../../../../Tests/Fixtures/MultiStark/memseg_two_shard/system.bin"
  claims := include_bytes "../../../../Tests/Fixtures/MultiStark/memseg_two_shard/claims.bin"
  proof := include_bytes "../../../../Tests/Fixtures/MultiStark/memseg_two_shard/proof.bin"

def prepFirst : Fixture where
  key := include_bytes "../../../../Tests/Fixtures/MultiStark/prep_first/system.bin"
  claims := include_bytes "../../../../Tests/Fixtures/MultiStark/prep_first/claims.bin"
  proof := include_bytes "../../../../Tests/Fixtures/MultiStark/prep_first/proof.bin"

def fixtures : List Fixture := [groupedPrep, memsegTwoShard, prepFirst]

/-- The mirror's root verifier at zero reserved words and the statement digest of the key and
claims bytes. -/
def rootAccepts (f : Fixture) : Nat :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList) (ofBytes f.proof.data.toList)

/-- The recursion entry's mirror at the packed BLAKE3 digests of the key and claims bytes. -/
def entryAccepts (f : Fixture) : Nat :=
  verifyMultiStarkProofPure (packDigest (blake3HashBytes (ofBytes f.key.data.toList)))
    (packDigest (blake3HashBytes (ofBytes f.claims.data.toList)))
    (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList) (ofBytes f.proof.data.toList)

/-- The key checks: the key decodes and passes `Pinned.keyOk`. -/
def keyChecks (f : Fixture) : Bool :=
  match decodeKey f.key with
  | some k => Ix.Cert.MultiStark.Pinned.keyOk k
  | none => false

/-- The runnable checks under the decoded key. -/
def runnable (f : Fixture) : Bool :=
  match decodeKey f.key with
  | some k => mirrorRunnableFullB f.key f.proof k
  | none => false

/-- The number of shards CertiFRI decodes. -/
def shardCount (f : Fixture) : Option Nat :=
  (decodeBatchPinned f.proof).map (·.batch.proofs.size)

/-! ## The checks -/

#guard fixtures.map shardCount == [some 1, some 2, some 1]

#guard fixtures.all fun f => Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned f.key f.claims f.proof

#guard fixtures.all fun f => rootAccepts f == 1

#guard fixtures.all fun f => entryAccepts f == 1

#guard fixtures.all keyChecks

#guard fixtures.all runnable

/-- The fixture with the low bit of the first byte of the last value claimed at `z₀` flipped (the
last extension element of the proof); the value stays canonical. Both verifiers reject it. -/
def changedPin (f : Fixture) : Fixture :=
  let n := f.proof.size - 24
  { f with proof := if h : n < f.proof.size then f.proof.set n (f.proof[n] ^^^ 1) h else f.proof }

#guard fixtures.all fun f =>
  !Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned (changedPin f).key (changedPin f).claims
    (changedPin f).proof && rootAccepts (changedPin f) == 0

end WireBridge.MirrorFixture
