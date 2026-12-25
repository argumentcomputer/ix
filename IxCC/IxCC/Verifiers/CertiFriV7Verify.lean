import IxCC.Crypto.B2M16
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-! # QUARANTINED (`P0-2.7` / `LDT_ONLY_NOT_FULL_STARK`): Standalone FRI LDT-Only Prototype (`CertiFriV7Verify`)

> **SECURITY QUARANTINE (`P0-2.7`):** This module verifies standalone binary FRI low-degree
> testing (LDT) **ONLY** — it performs **ZERO AIR constraint checks**, **ZERO DEEP/OOD
> quotient openings**, and **ZERO shrinker-circuit binding**. A constant-zero polynomial
> `P(X) ≡ 0` plus a 28-bit PoW nonce satisfies the LDT check for any `(claim, vk)` pair.
>
> Consequently, `verifyV7Proof` and `verifyV7ProofEnvelope` **UNCONDITIONALLY FAIL CLOSED**
> with `LDT_ONLY_NOT_FULL_STARK` so this module can NEVER be miswired as a full Protocol
> `v7` / `v7-zk` STARK verifier. Full `v7` / `v7-zk` verification must use `Cryptix.CertiFRI`.
> Standalone LDT microbenchmarks must explicitly opt in via `verifyFriLdtOnlyBenchUnsafe` /
> `verifyFriLdtOnlyEnvelopeBenchUnsafe` with `ldtBenchOnly := true`. -/

set_option autoImplicit false

namespace IxCC.Verifiers.CertiFriV7Verify

open IxCC.Crypto.B2M16
open IxMP.Field

/-! ## `CDHZ25` Parameters & Extension-Field Registry -/

def goldilocksOrder : Nat := 0xFFFFFFFF00000001
def v7HeaderLen : Nat := 141
def flagFixedOuterShape : UInt8 := 0x01
def zkLeafSaltBytes : Nat := 64
def maxBatchShardsFp5 : Nat := 4096
def maxBatchShardsFp6 : Nat := 4096

/-- Supported Goldilocks extension degrees (`Fp^5` / `Fp^6`). -/
inductive ExtDegree where
  | fp5
  | fp6
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExtDegree

def byte : ExtDegree → UInt8
  | .fp5 => 5
  | .fp6 => 6

def ofByte? : UInt8 → Option ExtDegree
  | 5 => some .fp5
  | _ => none

def maxBatchShards : ExtDegree → Nat
  | .fp5 => maxBatchShardsFp5
  | .fp6 => maxBatchShardsFp6

theorem ofByte?_fp5 : ofByte? ExtDegree.fp5.byte = some .fp5 := rfl

theorem ofByte?_fp6_rejected : ofByte? ExtDegree.fp6.byte = none := rfl

end ExtDegree

/-- Exact `CDHZ25` `CertiFRI v7-128` / `v7-128-zk` FRI parameters. -/
structure V7Params where
  logBlowup : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  maxLogArity : Nat
  logFinalPolyLen : Nat
  capHeight : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def innerLb3Params : V7Params :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

def innerLb4Params : V7Params :=
  { logBlowup := 4, numQueries := 142, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

def ep1Lb4Params : V7Params :=
  { logBlowup := 4, numQueries := 136, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

def meetsCdhz25Floor (p : V7Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  ((p.logBlowup == 3 && p.maxLogArity == 1 && p.logFinalPolyLen == 0 && p.numQueries ≥ 187) ||
   (p.logBlowup == 4 && p.maxLogArity == 1 && p.logFinalPolyLen == 0 && p.numQueries ≥ 142) ||
   (p.logBlowup == 4 && p.maxLogArity == 3 && p.logFinalPolyLen == 8 && p.numQueries == 136))

def validBatchShards (ext : ExtDegree) (shards : Nat) : Bool :=
  0 < shards && shards ≤ ext.maxBatchShards

theorem locked_presets_meet_cdhz25_floor :
    meetsCdhz25Floor innerLb3Params = true ∧
    meetsCdhz25Floor innerLb4Params = true ∧
    meetsCdhz25Floor ep1Lb4Params = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem cdhz25_4096_rejects_185_140_and_4097 :
    meetsCdhz25Floor { innerLb3Params with numQueries := 185 } = false ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 140 } = false ∧
    validBatchShards .fp5 4096 = true ∧
    validBatchShards .fp5 4097 = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Exact 141-Byte `F9 00` / `F9 02 [0x00, 0x06]` Header Codec -/

structure V7Header where
  zk : Bool
  extDegree : ExtDegree
  params : V7Params
  fixedOuterShape : Bool
  saltBytes : UInt8
  shrinkerVkDigest64 : Digest64
  claimDigest64 : Digest64
  deriving BEq, DecidableEq, Repr

inductive HeaderError where
  | legacyIxStark7Rejected
  | truncated (expected available : Nat)
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | invalidExtDegree (byte : UInt8)
  | invalidFlags (flags : UInt8)
  | missingFixedOuterShape
  | invalidSaltBytes (zk : Bool) (saltBytes : UInt8)
  | paramsBelowCdhz25Floor
  | digestDecodeFailed
  deriving BEq, DecidableEq, Repr

@[inline] private def byteOrZero (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i]'h else 0

@[inline] private def pushU16LE (out : ByteArray) (v : UInt16) : ByteArray :=
  (out.push v.toUInt8).push (v >>> 8).toUInt8

@[inline] private def readU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero bs off).toUInt16 ||| ((byteOrZero bs (off + 1)).toUInt16 <<< 8)

@[inline] private def pushU32LE (out : ByteArray) (v : UInt32) : ByteArray :=
  ((((out.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push
    (v >>> 24).toUInt8)

@[inline] private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  (byteOrZero bs off).toUInt32
    ||| ((byteOrZero bs (off + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero bs (off + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero bs (off + 3)).toUInt32 <<< 24)

@[inline] private def pushU64LE (out : ByteArray) (v : UInt64) : ByteArray :=
  ((((((((out.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push
    (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push
    (v >>> 48).toUInt8).push (v >>> 56).toUInt8)

@[inline] private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  (byteOrZero bs off).toUInt64
    ||| ((byteOrZero bs (off + 1)).toUInt64 <<< 8)
    ||| ((byteOrZero bs (off + 2)).toUInt64 <<< 16)
    ||| ((byteOrZero bs (off + 3)).toUInt64 <<< 24)
    ||| ((byteOrZero bs (off + 4)).toUInt64 <<< 32)
    ||| ((byteOrZero bs (off + 5)).toUInt64 <<< 40)
    ||| ((byteOrZero bs (off + 6)).toUInt64 <<< 48)
    ||| ((byteOrZero bs (off + 7)).toUInt64 <<< 56)

def isLegacyIxStark7 (bs : ByteArray) : Bool :=
  bs.size ≥ 8 &&
  byteOrZero bs 0 == 0x49 && byteOrZero bs 1 == 0x58 &&
  byteOrZero bs 2 == 0x53 && byteOrZero bs 3 == 0x54 &&
  byteOrZero bs 4 == 0x41 && byteOrZero bs 5 == 0x52 &&
  byteOrZero bs 6 == 0x4B && byteOrZero bs 7 == 0x37

def encodeHeader (h : V7Header) : Except HeaderError ByteArray := do
  if h.zk && !h.fixedOuterShape then
    throw .missingFixedOuterShape
  if h.zk && h.saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true h.saltBytes)
  if !h.zk && h.saltBytes != 0 then
    throw (.invalidSaltBytes false h.saltBytes)
  if !meetsCdhz25Floor h.params then
    throw .paramsBelowCdhz25Floor
  let flags : UInt8 := if h.fixedOuterShape then flagFixedOuterShape else 0
  let tag1 : UInt8 := if h.zk then 0x02 else 0x00
  let out := (ByteArray.emptyWithCapacity v7HeaderLen)
    |>.push 0xF9 |>.push tag1 |>.push 0x00 |>.push 0x06
    |>.push h.extDegree.byte
    |>.push h.params.logBlowup.toUInt8
  let out := (pushU16LE out h.params.numQueries.toUInt16)
    |>.push h.params.queryPowBits.toUInt8
    |>.push h.params.maxLogArity.toUInt8
    |>.push h.params.logFinalPolyLen.toUInt8
    |>.push flags
    |>.push h.saltBytes
  pure (out ++ h.shrinkerVkDigest64.toBytes ++ h.claimDigest64.toBytes)

def decodeHeader (bs : ByteArray) : Except HeaderError V7Header := do
  if isLegacyIxStark7 bs then
    throw .legacyIxStark7Rejected
  if bs.size < v7HeaderLen then
    throw (.truncated v7HeaderLen bs.size)
  let b0 := byteOrZero bs 0
  let b1 := byteOrZero bs 1
  let zk ← match b0, b1 with
    | 0xF9, 0x00 => pure false
    | 0xF9, 0x02 => pure true
    | _, _ => throw (.invalidTag b0 b1)
  let maj := byteOrZero bs 2
  let min := byteOrZero bs 3
  if maj != 0x00 || min != 0x06 then
    throw (.invalidVersion maj min)
  let extB := byteOrZero bs 4
  let extDeg ← match ExtDegree.ofByte? extB with
    | some e => pure e
    | none => throw (.invalidExtDegree extB)
  let logBlowup := (byteOrZero bs 5).toNat
  let numQueries := (readU16LE bs 6).toNat
  let queryPowBits := (byteOrZero bs 8).toNat
  let maxLogArity := (byteOrZero bs 9).toNat
  let logFinalPolyLen := (byteOrZero bs 10).toNat
  let flags := byteOrZero bs 11
  if (flags &&& (~~~flagFixedOuterShape)) != 0 then
    throw (.invalidFlags flags)
  let fixedOuterShape := (flags &&& flagFixedOuterShape) != 0
  let saltBytes := byteOrZero bs 12
  if zk && !fixedOuterShape then
    throw .missingFixedOuterShape
  if zk && saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true saltBytes)
  if !zk && saltBytes != 0 then
    throw (.invalidSaltBytes false saltBytes)
  let params : V7Params := {
    logBlowup, numQueries, commitPowBits := 0, queryPowBits,
    maxLogArity, logFinalPolyLen, capHeight := 0
  }
  if !meetsCdhz25Floor params then
    throw .paramsBelowCdhz25Floor
  let vk ← match Digest64.ofBytesAt? bs 13 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  let cl ← match Digest64.ofBytesAt? bs 77 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  pure { zk, extDegree := extDeg, params, fixedOuterShape, saltBytes,
         shrinkerVkDigest64 := vk, claimDigest64 := cl }

theorem encodeHeader_size {h : V7Header} {bs : ByteArray}
    (hok : encodeHeader h = .ok bs) : bs.size = v7HeaderLen := by
  unfold encodeHeader at hok
  simp only [bind, Except.bind] at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  subst hok
  simp [ByteArray.size_append, ByteArray.size_push, Digest64.toBytes_size, pushU16LE, v7HeaderLen]
  rfl

theorem legacy_ixstark7_rejected :
    decodeHeader (ByteArray.mk #[0x49, 0x58, 0x53, 0x54, 0x41, 0x52, 0x4B, 0x37]) =
      .error .legacyIxStark7Rejected := rfl

theorem non_v7_128_tags_rejected (bs : ByteArray)
    (hsize : bs.size ≥ v7HeaderLen)
    (h0 : byteOrZero bs 0 = 0xF9)
    (h1 : byteOrZero bs 1 = 0x01 ∨ byteOrZero bs 1 = 0x11) :
    (decodeHeader bs).isOk = false := by
  unfold decodeHeader
  have hnot : isLegacyIxStark7 bs = false := by simp [isLegacyIxStark7, h0]
  have hlen : ¬ bs.size < v7HeaderLen := Nat.not_lt.mpr hsize
  rcases h1 with h1 | h1 <;>
    simp [hnot, hlen, h0, h1, Except.isOk, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem decodeHeader_implies_certified {bs : ByteArray} {h : V7Header}
    (hok : decodeHeader bs = .ok h) :
    meetsCdhz25Floor h.params = true ∧
    (h.zk = true → h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8) ∧
    (h.zk = false → h.saltBytes = 0) := by
  unfold decodeHeader at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok
  · repeat (first | (split at hok) | cases hok | dsimp only at hok)
    all_goals first
      | cases hok
      | refine ⟨by simp_all, fun hzk => ⟨by simp_all [bne_iff_ne], by simp_all [bne_iff_ne]⟩,
                fun _ => by simp_all [bne_iff_ne]⟩
  · repeat (first | (split at hok) | cases hok | dsimp only at hok)
    all_goals first
      | cases hok
      | refine ⟨by simp_all, fun _ => ⟨by simp_all [bne_iff_ne], by simp_all [bne_iff_ne]⟩,
                fun hnzk => by simp_all [bne_iff_ne]⟩
  · cases hok

/-! ## All 14 Frozen `V7Domain` Personal Tags & `V7Challenger` -/

inductive V7Domain where
  | v7MerkleLeaf
  | v7MerkleCompress
  | v7TranscriptAbsorbSingle
  | v7TranscriptSqueezeSingle
  | v7TranscriptAbsorbBatch
  | v7TranscriptSqueezeBatch
  | v7VerifyingKey
  | v7ZkMerkleLeaf
  | v7ZkMerkleCompress
  | v7ZkTranscriptAbsorbSingle
  | v7ZkTranscriptSqueezeSingle
  | v7ZkTranscriptAbsorbBatch
  | v7ZkTranscriptSqueezeBatch
  | v7ZkVerifyingKey
  deriving BEq, DecidableEq, Repr, Inhabited

namespace V7Domain

def personal : V7Domain → ByteArray
  | .v7MerkleLeaf                => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6c, 0x66, 0x00]
  | .v7MerkleCompress            => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6e, 0x64, 0x00]
  | .v7TranscriptAbsorbSingle    => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00]
  | .v7TranscriptSqueezeSingle   => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00]
  | .v7TranscriptAbsorbBatch     => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00]
  | .v7TranscriptSqueezeBatch    => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00]
  | .v7VerifyingKey              => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x65, 0x73, 0x74, 0x00]
  | .v7ZkMerkleLeaf              => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6c, 0x66, 0x00, 0x00]
  | .v7ZkMerkleCompress          => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6e, 0x64, 0x00, 0x00]
  | .v7ZkTranscriptAbsorbSingle  => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00, 0x00]
  | .v7ZkTranscriptSqueezeSingle => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00, 0x00]
  | .v7ZkTranscriptAbsorbBatch   => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00, 0x00]
  | .v7ZkTranscriptSqueezeBatch  => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00, 0x00]
  | .v7ZkVerifyingKey            => ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x73, 0x00]

def hashBytes (d : V7Domain) (msg : ByteArray) : Digest64 :=
  hashWithSaltPersonal ByteArray.empty d.personal msg

def compressPair (d : V7Domain) (left right : Digest64) : Digest64 :=
  hashPair64WithSaltPersonal ByteArray.empty d.personal left right

end V7Domain

structure V7Challenger where
  absorbDomain : V7Domain
  squeezeDomain : V7Domain
  state : Digest64
  round : UInt64
  pending : ByteArray
  squeezeCtr : UInt64
  outWords : Array UInt64
  outPos : Nat
  deriving BEq, DecidableEq

namespace V7Challenger

private def digest64Words (d : Digest64) : Array UInt64 :=
  #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

def init (seed : ByteArray) (absorbDomain squeezeDomain : V7Domain) : V7Challenger :=
  let msg := (pushU64LE ByteArray.empty 0) ++ Digest64.zero.toBytes ++ seed
  { absorbDomain, squeezeDomain, state := absorbDomain.hashBytes msg, round := 0,
    pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }

def observeBytes (c : V7Challenger) (bytes : ByteArray) : V7Challenger :=
  { c with pending := c.pending ++ bytes, squeezeCtr := 0, outWords := #[], outPos := 8 }

def observeU64 (c : V7Challenger) (v : UInt64) : V7Challenger :=
  c.observeBytes (pushU64LE ByteArray.empty v)

def observeDigest64 (c : V7Challenger) (d : Digest64) : V7Challenger :=
  c.observeBytes d.toBytes

def flushIfPending (c : V7Challenger) : V7Challenger :=
  if c.pending.size == 0 then c
  else
    let nextRound := c.round + 1
    let msg := (pushU64LE ByteArray.empty nextRound) ++ c.state.toBytes ++ c.pending
    { c with
      state := c.absorbDomain.hashBytes msg, round := nextRound,
      pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }

def squeezeBlock (c : V7Challenger) : V7Challenger × Array UInt64 :=
  let c := c.flushIfPending
  let msg := pushU64LE (pushU64LE ByteArray.empty c.round ++ c.state.toBytes) c.squeezeCtr
  let words := digest64Words (c.squeezeDomain.hashBytes msg)
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := words, outPos := 0 }, words)

def sampleU64 (c : V7Challenger) : V7Challenger × UInt64 :=
  let c := c.flushIfPending
  if h : c.outPos < c.outWords.size then
    ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let (c', words) := c.squeezeBlock
    ({ c' with outPos := 1 }, words.getD 0 0)

def sampleBaseAux (fuel : Nat) (c : V7Challenger) : V7Challenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | n + 1 =>
    let (c', w) := c.sampleU64
    if w.toNat < goldilocksOrder then (c', some ⟨w⟩)
    else sampleBaseAux n c'

def sampleExt5 (c : V7Challenger) (fuel : Nat := 64) : V7Challenger × Option Fp5 :=
  let (c1, x0) := sampleBaseAux fuel c
  let (c2, x1) := sampleBaseAux fuel c1
  let (c3, x2) := sampleBaseAux fuel c2
  let (c4, x3) := sampleBaseAux fuel c3
  let (c5, x4) := sampleBaseAux fuel c4
  match x0, x1, x2, x3, x4 with
  | some a0, some a1, some a2, some a3, some a4 => (c5, some ⟨a0, a1, a2, a3, a4⟩)
  | _, _, _, _, _ => (c5, none)

def sampleBits (c : V7Challenger) (bits : Nat) : V7Challenger × UInt64 :=
  let (c', w) := c.sampleU64
  if bits == 0 then (c', 0)
  else (c', w &&& ((1 : UInt64) <<< bits.toUInt64) - 1)

end V7Challenger

/-! ## `Fp5` & `Goldilocks` Wire Helpers and Domain Roots -/

def encodeFp5 (x : Fp5) : ByteArray :=
  let b := pushU64LE (ByteArray.emptyWithCapacity 40) x.c0.val
  let b := pushU64LE b x.c1.val
  let b := pushU64LE b x.c2.val
  let b := pushU64LE b x.c3.val
  pushU64LE b x.c4.val

def decodeFp5At (bs : ByteArray) (off : Nat) : Except String (Fp5 × Nat) :=
  if off + 40 > bs.size then
    .error "v7 verify: truncated Fp5 element"
  else
    let c0 := readU64LE bs off
    let c1 := readU64LE bs (off + 8)
    let c2 := readU64LE bs (off + 16)
    let c3 := readU64LE bs (off + 24)
    let c4 := readU64LE bs (off + 32)
    if c0.toNat ≥ goldilocksOrder || c1.toNat ≥ goldilocksOrder ||
       c2.toNat ≥ goldilocksOrder || c3.toNat ≥ goldilocksOrder ||
       c4.toNat ≥ goldilocksOrder then
      .error "v7 verify: non-canonical Goldilocks coordinate in Fp5"
    else
      .ok (⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩, ⟨c3⟩, ⟨c4⟩⟩, off + 40)

/-- `2⁻¹ mod (2^64 - 2^32 + 1) = (p + 1) / 2`. -/
def invTwoGL : Goldilocks := ⟨0x7FFFFFFF80000001⟩

/-- Primitive `2^logSize`-th root of unity in Goldilocks (`7^((p-1) / 2^logSize)`). -/
def twoAdicRoot (logSize : Nat) : Goldilocks :=
  if logSize > 32 then Goldilocks.one
  else Goldilocks.pow ⟨7⟩ ((Goldilocks.modulus - 1) >>> logSize)

/-- Evaluate `p(X) ∈ Fp5[X]` at `x ∈ Goldilocks` using Horner's rule. -/
def evalFp5Poly (coeffs : List Fp5) (x : Goldilocks) : Fp5 :=
  coeffs.foldr (fun c acc => Fp5.add c (Fp5.mulBase x acc)) Fp5.zero

/-- Binary FRI folding step over `Fp5`:
`next = (y0 + y1) / 2 + β * (y0 - y1) / (2 * x)`. -/
def friFoldPair (y0 y1 : Fp5) (x : Goldilocks) (beta : Fp5) : Fp5 :=
  let sum := Fp5.add y0 y1
  let diff := Fp5.sub y0 y1
  let evenPart := Fp5.mulBase invTwoGL sum
  let inv2x := Goldilocks.mul invTwoGL (Goldilocks.inv x)
  let oddPart := Fp5.mul beta (Fp5.mulBase inv2x diff)
  Fp5.add evenPart oddPart

/-! ## Salted Single-Block `128 B` `BLAKE2b-512` Merkle Proof Structure -/

def leafDigestV7 (zk : Bool) (y0 y1 : Fp5) (salt : ByteArray) : Digest64 :=
  let dom := if zk then V7Domain.v7ZkMerkleLeaf else V7Domain.v7MerkleLeaf
  dom.hashBytes (encodeFp5 y0 ++ encodeFp5 y1 ++ salt)

def nodeDigestV7 (zk : Bool) (left right : Digest64) : Digest64 :=
  let dom := if zk then V7Domain.v7ZkMerkleCompress else V7Domain.v7MerkleCompress
  dom.compressPair left right

def evalV7MerklePath (zk : Bool) (idx : Nat) (cur : Digest64) : List Digest64 → Digest64
  | [] => cur
  | sib :: rest =>
    let parent :=
      if idx % 2 == 0 then nodeDigestV7 zk cur sib
      else nodeDigestV7 zk sib cur
    evalV7MerklePath zk (idx / 2) parent rest

structure FriPairOpening where
  y0 : Fp5
  y1 : Fp5
  salt : ByteArray  -- empty (`0 B`) for `F9 00`; exact `64 B` for `F9 02`
  siblings : List Digest64
  deriving BEq, DecidableEq

structure FriRoundCommit where
  root : Digest64
  openings : List FriPairOpening  -- length = `header.params.numQueries`
  deriving BEq, DecidableEq

/-- Full self-contained `CertiFRI v7-128` (`F9 00`) or `v7-128-zk` (`F9 02`) proof object. -/
structure V7Proof where
  header : V7Header
  logDomainSize : UInt8
  powNonce : UInt64
  rounds : List FriRoundCommit
  finalPoly : List Fp5
  deriving BEq, DecidableEq

/-! ## Binary Wire Codec for `V7Proof` -/

private def encodeOpening (saltLen : Nat) (o : FriPairOpening) : Except String ByteArray := do
  if o.salt.size != saltLen then
    throw s!"v7 encode: salt length {o.salt.size} != expected {saltLen}"
  let mut out := encodeFp5 o.y0 ++ encodeFp5 o.y1 ++ o.salt
  out := out.push o.siblings.length.toUInt8
  for s in o.siblings do
    out := out ++ s.toBytes
  pure out

private def encodeOpenings (saltLen : Nat) : List FriPairOpening → Except String ByteArray
  | [] => .ok ByteArray.empty
  | o :: rest => do
    let b ← encodeOpening saltLen o
    let bs ← encodeOpenings saltLen rest
    pure (b ++ bs)

private def encodeRounds (saltLen : Nat) : List FriRoundCommit → Except String ByteArray
  | [] => .ok ByteArray.empty
  | r :: rest => do
    let ops ← encodeOpenings saltLen r.openings
    let tail ← encodeRounds saltLen rest
    pure (r.root.toBytes ++ ops ++ tail)

private def encodeFp5List : List Fp5 → ByteArray
  | [] => ByteArray.empty
  | x :: rest => encodeFp5 x ++ encodeFp5List rest

/-- Encode a complete `F9 00` / `F9 02` proof envelope. -/
def encodeV7Proof (p : V7Proof) : Except String ByteArray := do
  let hdr ← (encodeHeader p.header).mapError (fun e => s!"v7 encode header: {repr e}")
  let saltLen := p.header.saltBytes.toNat
  let roundsBytes ← encodeRounds saltLen p.rounds
  let fpBytes := encodeFp5List p.finalPoly
  let metaBytes := (pushU64LE ((ByteArray.emptyWithCapacity 14).push p.logDomainSize) p.powNonce)
    |>.push p.rounds.length.toUInt8
  let fpHdr := pushU32LE ByteArray.empty p.finalPoly.length.toUInt32
  pure (hdr ++ metaBytes ++ roundsBytes ++ fpHdr ++ fpBytes)

private def decodeDigests (bs : ByteArray) : Nat → Nat → Except String (List Digest64 × Nat)
  | 0, off => .ok ([], off)
  | k + 1, off =>
    match Digest64.ofBytesAt? bs off with
    | none => .error "v7 decode: truncated Merkle sibling digest"
    | some d => do
      let (rest, off') ← decodeDigests bs k (off + 64)
      pure (d :: rest, off')

private def decodeOpening (saltLen : Nat) (bs : ByteArray) (off : Nat) :
    Except String (FriPairOpening × Nat) := do
  let (y0, off1) ← decodeFp5At bs off
  let (y1, off2) ← decodeFp5At bs off1
  if off2 + saltLen + 1 > bs.size then
    throw "v7 decode: truncated opening salt or depth"
  let salt := bs.extract off2 (off2 + saltLen)
  let off3 := off2 + saltLen
  let depth := (byteOrZero bs off3).toNat
  let (siblings, off4) ← decodeDigests bs depth (off3 + 1)
  pure ({ y0, y1, salt, siblings }, off4)

private def decodeOpenings (saltLen : Nat) (bs : ByteArray) :
    Nat → Nat → Except String (List FriPairOpening × Nat)
  | 0, off => .ok ([], off)
  | k + 1, off => do
    let (o, off1) ← decodeOpening saltLen bs off
    let (rest, off2) ← decodeOpenings saltLen bs k off1
    pure (o :: rest, off2)

private def decodeRounds (saltLen numQueries : Nat) (bs : ByteArray) :
    Nat → Nat → Except String (List FriRoundCommit × Nat)
  | 0, off => .ok ([], off)
  | k + 1, off =>
    match Digest64.ofBytesAt? bs off with
    | none => .error "v7 decode: truncated FRI round commitment"
    | some root => do
      let (openings, off1) ← decodeOpenings saltLen bs numQueries (off + 64)
      let (rest, off2) ← decodeRounds saltLen numQueries bs k off1
      pure ({ root, openings } :: rest, off2)

private def decodeFp5List (bs : ByteArray) : Nat → Nat → Except String (List Fp5 × Nat)
  | 0, off => .ok ([], off)
  | k + 1, off => do
    let (x, off1) ← decodeFp5At bs off
    let (rest, off2) ← decodeFp5List bs k off1
    pure (x :: rest, off2)

/-- Strictly decode a complete `F9 00` / `F9 02` proof envelope (zero trailing bytes). -/
def decodeV7Proof (bs : ByteArray) : Except String V7Proof := do
  let header ← (decodeHeader bs).mapError (fun e => s!"v7 decode header: {repr e}")
  if v7HeaderLen + 10 > bs.size then
    throw "v7 decode: truncated metadata"
  let logDomainSize := byteOrZero bs v7HeaderLen
  let powNonce := readU64LE bs (v7HeaderLen + 1)
  let numRounds := (byteOrZero bs (v7HeaderLen + 9)).toNat
  let saltLen := header.saltBytes.toNat
  let (rounds, off1) ← decodeRounds saltLen header.params.numQueries bs numRounds (v7HeaderLen + 10)
  if off1 + 4 > bs.size then
    throw "v7 decode: truncated final polynomial length"
  let fpLen := (readU32LE bs off1).toNat
  let (finalPoly, off2) ← decodeFp5List bs fpLen (off1 + 4)
  if off2 != bs.size then
    throw s!"v7 decode: trailing bytes ({bs.size - off2})"
  pure { header, logDomainSize, powNonce, rounds, finalPoly }

/-! ## Full Adaptive Transcript, Merkle, and Binary FRI Verification -/

private def sampleFoldChallenges (c : V7Challenger) :
    List FriRoundCommit → Except String (V7Challenger × List Fp5)
  | [] => .ok (c, [])
  | r :: rest => do
    let c1 := c.observeDigest64 r.root
    let (c2, beta?) := c1.sampleExt5
    match beta? with
    | none => .error "v7 verify: Fiat-Shamir challenge sampling exhausted"
    | some beta =>
      let (c3, restBetas) ← sampleFoldChallenges c2 rest
      pure (c3, beta :: restBetas)

private def sampleQueryIndices (c : V7Challenger) (mask : UInt64) :
    Nat → V7Challenger × List Nat
  | 0 => (c, [])
  | k + 1 =>
    let (c1, w) := c.sampleU64
    let (c2, rest) := sampleQueryIndices c1 mask k
    (c2, (w &&& mask).toNat :: rest)

/-- Verify one query chain across all FRI rounds (`domIdx` = coset position mod `2^logHalf`). -/
private def verifyQueryChain (zk : Bool) (saltLen : Nat) (finalPoly : List Fp5)
    (qSlot : Nat) : Nat → Nat → Goldilocks → Option Fp5 → List (FriRoundCommit × Fp5) →
    Except String Unit
  | _, _, _, none, [] => .error "v7 verify: proof contains zero FRI rounds"
  | domIdx, _, omega, some expected, [] =>
    let x := Goldilocks.pow omega domIdx
    let actual := evalFp5Poly finalPoly x
    if actual == expected then .ok ()
    else .error "v7 verify: final polynomial mismatch"
  | domIdx, logHalf, omega, expectedPrev?, (r, beta) :: rest =>
    match r.openings[qSlot]? with
    | none => .error s!"v7 verify: missing query opening #{qSlot}"
    | some op =>
      let half := 1 <<< logHalf
      let pairIdx := domIdx % half
      if op.salt.size != saltLen then
        .error "v7 verify: invalid leaf salt size"
      else if op.siblings.length != logHalf then
        .error s!"v7 verify: Merkle path depth {op.siblings.length} != {logHalf}"
      else
        let leaf := leafDigestV7 zk op.y0 op.y1 op.salt
        let root := evalV7MerklePath zk pairIdx leaf op.siblings
        if root != r.root then
          .error s!"v7 verify: Merkle opening mismatch at query #{qSlot}"
        else
          let prevOk :=
            match expectedPrev? with
            | none => true
            | some exp =>
              if domIdx < half then op.y0 == exp else op.y1 == exp
          if !prevOk then
            .error s!"v7 verify: FRI fold value mismatch at query #{qSlot}"
          else
            let x := Goldilocks.pow omega pairIdx
            let folded := friFoldPair op.y0 op.y1 x beta
            let omegaNext := Goldilocks.mul omega omega
            verifyQueryChain zk saltLen finalPoly qSlot pairIdx (logHalf - 1) omegaNext (some folded) rest

private def verifyAllQueries (zk : Bool) (saltLen : Nat) (finalPoly : List Fp5)
    (logHalf : Nat) (omega : Goldilocks) (pairs : List (FriRoundCommit × Fp5)) :
    Nat → List Nat → Except String Unit
  | _, [] => .ok ()
  | qSlot, domIdx :: rest => do
    verifyQueryChain zk saltLen finalPoly qSlot domIdx logHalf omega none pairs
    verifyAllQueries zk saltLen finalPoly logHalf omega pairs (qSlot + 1) rest

private def verifyV7ProofBody (p : V7Proof) (expectedVk? : Option AddressV1) :
    Except String Unit := do
  let h := p.header
  match expectedVk? with
  | some vk =>
    if h.shrinkerVkDigest64.toBytes != vk.hash then
      throw "v7 verify: verifying-key digest mismatch"
  | none => pure ()
  let logDom := p.logDomainSize.toNat
  if logDom == 0 || logDom > 24 then
    throw s!"v7 verify: invalid logDomainSize {logDom}"
  if logDom <= h.params.logBlowup then
    throw s!"v7 verify: logDomainSize {logDom} must exceed logBlowup {h.params.logBlowup}"
  if p.rounds.isEmpty || p.rounds.length > logDom then
    throw "v7 verify: invalid FRI round count"
  if p.finalPoly.length != (1 <<< (logDom - p.rounds.length)) then
    throw "v7 verify: final polynomial length mismatch"
  let absDom := if h.zk then V7Domain.v7ZkTranscriptAbsorbSingle else V7Domain.v7TranscriptAbsorbSingle
  let sqzDom := if h.zk then V7Domain.v7ZkTranscriptSqueezeSingle else V7Domain.v7TranscriptSqueezeSingle
  let c0 := (V7Challenger.init h.claimDigest64.toBytes absDom sqzDom).observeDigest64 h.shrinkerVkDigest64
  let (c1, betas) ← sampleFoldChallenges c0 p.rounds
  let c2 := c1.observeU64 p.powNonce
  let (_, powWord) := c2.sampleBits (min h.params.queryPowBits 64)
  if h.params.queryPowBits > 0 && powWord != 0 then
    throw "v7 verify: PoW grinding check failed"
  let c3 := c2
  let domMask : UInt64 := ((1 : UInt64) <<< p.logDomainSize.toUInt64) - 1
  let (_, qIdxs) := sampleQueryIndices c3 domMask h.params.numQueries
  let omega := twoAdicRoot logDom
  let pairs := p.rounds.zip betas
  verifyAllQueries h.zk h.saltBytes.toNat p.finalPoly (logDom - 1) omega pairs 0 qIdxs

/-- Mandatory quarantine diagnostic returned whenever `CertiFriV7Verify` is invoked for
STARK claim verification (or LDT microbenchmarking without explicit `ldtBenchOnly := true`). -/
def ldtOnlyNotFullStarkError : String :=
  "LDT_ONLY_NOT_FULL_STARK: IxCC.Verifiers.CertiFriV7Verify implements standalone binary FRI LDT only (zero AIR constraints, zero DEEP/OOD quotient, zero shrinker circuit binding) and MUST NOT be used for STARK claim verification; wire Cryptix.CertiFRI instead."

/-- **LDT-ONLY MICROBENCHMARK ENTRYPOINT (`NOT` A FULL STARK VERIFIER):**
Verifies header + standalone binary FRI low-degree testing ONLY when the caller explicitly
passes `ldtBenchOnly := true`. Fails closed with `LDT_ONLY_NOT_FULL_STARK` whenever
`ldtBenchOnly = false`. Never use to accept any STARK claim. -/
def verifyFriLdtOnlyBenchUnsafe (p : V7Proof) (expectedClaim : AddressV1)
    (expectedVk? : Option AddressV1 := none) (requireZk : Bool := false)
    (ldtBenchOnly : Bool := false) :
    Except String V7Header :=
  if !ldtBenchOnly then
    .error ldtOnlyNotFullStarkError
  else
    let h := p.header
    if requireZk && !h.zk then
      .error "v7 ldt-bench: ZK proof (F9 02) required, got transparent F9 00"
    else if h.zk && !h.fixedOuterShape then
      .error "v7 ldt-bench: F9 02 missing fixedOuterShape"
    else if h.zk && h.saltBytes != zkLeafSaltBytes.toUInt8 then
      .error "v7 ldt-bench: F9 02 saltBytes must be 64"
    else if !h.zk && h.saltBytes != 0 then
      .error "v7 ldt-bench: F9 00 saltBytes must be 0"
    else if !meetsCdhz25Floor h.params then
      .error "v7 ldt-bench: FRI parameters below CDHZ25 128-bit PQ floor"
    else if h.claimDigest64.toBytes != expectedClaim.hash then
      .error "v7 ldt-bench: claim digest mismatch"
    else
      match verifyV7ProofBody p expectedVk? with
      | .error e => .error e
      | .ok () => .ok h

/-- **LDT-ONLY MICROBENCHMARK ENVELOPE ENTRYPOINT (`NOT` A FULL STARK VERIFIER):**
Requires explicit `ldtBenchOnly := true`; otherwise fails closed with `LDT_ONLY_NOT_FULL_STARK`. -/
def verifyFriLdtOnlyEnvelopeBenchUnsafe (bytes : ByteArray) (expectedClaim : AddressV1)
    (expectedVk? : Option AddressV1 := none) (requireZk : Bool := false)
    (ldtBenchOnly : Bool := false) :
    Except String V7Header := do
  if !ldtBenchOnly then
    throw ldtOnlyNotFullStarkError
  let p ← decodeV7Proof bytes
  verifyFriLdtOnlyBenchUnsafe p expectedClaim expectedVk? requireZk true

/-- **QUARANTINED (`P0-2.7` / `LDT_ONLY_NOT_FULL_STARK`):**
Unconditionally fails closed on claim verification. This module implements standalone
binary FRI LDT only (zero AIR constraints, zero DEEP/OOD quotient, zero circuit binding)
and can NEVER be used as a full Protocol `v7` / `v7-zk` STARK verifier. -/
def verifyV7Proof (_p : V7Proof) (_expectedClaim : AddressV1)
    (_expectedVk? : Option AddressV1 := none) (_requireZk : Bool := false) :
    Except String V7Header :=
  .error ldtOnlyNotFullStarkError

/-- **QUARANTINED (`P0-2.7` / `LDT_ONLY_NOT_FULL_STARK`):**
Unconditionally fails closed on claim verification so no caller (including `CertiFriV7Main`
or `ExeArgVerify`) can accept an LDT-only proof as a full STARK proof. -/
def verifyV7ProofEnvelope (_bytes : ByteArray) (_expectedClaim : AddressV1)
    (_expectedVk? : Option AddressV1 := none) (_requireZk : Bool := false) :
    Except String V7Header :=
  .error ldtOnlyNotFullStarkError

/-! ## Soundness & Fail-Closed Quarantine Theorems -/

theorem verifyV7Proof_quarantined_fails_closed (p : V7Proof)
    (expectedClaim : AddressV1) (expectedVk? : Option AddressV1) (requireZk : Bool) :
    (verifyV7Proof p expectedClaim expectedVk? requireZk).isOk = false := rfl

theorem verifyV7ProofEnvelope_quarantined_fails_closed (bytes : ByteArray)
    (expectedClaim : AddressV1) (expectedVk? : Option AddressV1) (requireZk : Bool) :
    (verifyV7ProofEnvelope bytes expectedClaim expectedVk? requireZk).isOk = false := rfl

theorem verifyFriLdtOnlyBenchUnsafe_requires_opt_in (p : V7Proof)
    (expectedClaim : AddressV1) (expectedVk? : Option AddressV1) (requireZk : Bool) :
    (verifyFriLdtOnlyBenchUnsafe p expectedClaim expectedVk? requireZk false).isOk = false := rfl

theorem verifyFriLdtOnlyEnvelopeBenchUnsafe_requires_opt_in (bytes : ByteArray)
    (expectedClaim : AddressV1) (expectedVk? : Option AddressV1) (requireZk : Bool) :
    (verifyFriLdtOnlyEnvelopeBenchUnsafe bytes expectedClaim expectedVk? requireZk false).isOk = false := rfl

theorem verifyFriLdtOnlyEnvelopeBenchUnsafe_implies_certified_header {bytes : ByteArray}
    {expectedClaim : AddressV1} {expectedVk? : Option AddressV1} {requireZk : Bool}
    {ldtBenchOnly : Bool} {h : V7Header}
    (hok : verifyFriLdtOnlyEnvelopeBenchUnsafe bytes expectedClaim expectedVk? requireZk ldtBenchOnly = .ok h) :
    ldtBenchOnly = true ∧
    meetsCdhz25Floor h.params = true ∧
    h.claimDigest64.toBytes = expectedClaim.hash ∧
    (requireZk = true → h.zk = true) ∧
    (h.zk = true → h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8) := by
  cases ldtBenchOnly with
  | false =>
    simp [verifyFriLdtOnlyEnvelopeBenchUnsafe, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
  | true =>
    have step : ∀ {p : V7Proof},
        verifyFriLdtOnlyBenchUnsafe p expectedClaim expectedVk? requireZk true = .ok h →
        meetsCdhz25Floor h.params = true ∧
        h.claimDigest64.toBytes = expectedClaim.hash ∧
        (requireZk = true → h.zk = true) ∧
        (h.zk = true → h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8) := by
      intro p hp
      unfold verifyFriLdtOnlyBenchUnsafe at hp
      dsimp only at hp
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      split at hp; · cases hp
      next h1 =>
        split at hp; · cases hp
        next h2 =>
          split at hp; · cases hp
          next h3 =>
            split at hp; · cases hp
            next h4 =>
              split at hp; · cases hp
              next h5 =>
                split at hp; · cases hp
                next h6 =>
                  have htail : p.header = h := by
                    cases hb : verifyV7ProofBody p expectedVk? with
                    | error e => rw [hb] at hp; cases hp
                    | ok u => cases u; rw [hb] at hp; exact Except.ok.inj hp
                  subst htail
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · cases hf : meetsCdhz25Floor p.header.params with
                    | true => rfl | false => simp [hf] at h5
                  · cases hc : (p.header.claimDigest64.toBytes == expectedClaim.hash) with
                    | true => exact beq_iff_eq.mp hc | false => simp [bne, hc] at h6
                  · intro hreq; cases hzk : p.header.zk with
                    | true => rfl | false => simp [hreq, hzk] at h1
                  · intro hzk
                    refine ⟨?_, ?_⟩
                    · cases hfx : p.header.fixedOuterShape with
                      | true => rfl | false => simp [hzk, hfx] at h2
                    · cases hs : (p.header.saltBytes == zkLeafSaltBytes.toUInt8) with
                      | true => exact beq_iff_eq.mp hs | false => simp [hzk, bne, hs] at h3
    unfold verifyFriLdtOnlyEnvelopeBenchUnsafe at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hok
    cases hd : decodeV7Proof bytes with
    | error e => rw [hd] at hok; cases hok
    | ok p => rw [hd] at hok; exact ⟨rfl, step hok⟩

theorem verifyV7ProofEnvelope_implies_certified_header {bytes : ByteArray}
    {expectedClaim : AddressV1} {expectedVk? : Option AddressV1} {requireZk : Bool}
    {h : V7Header}
    (hok : verifyV7ProofEnvelope bytes expectedClaim expectedVk? requireZk = .ok h) :
    meetsCdhz25Floor h.params = true ∧
    h.claimDigest64.toBytes = expectedClaim.hash ∧
    (requireZk = true → h.zk = true) ∧
    (h.zk = true → h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8) := by
  cases hok

theorem verifyV7Proof_rejects_non_zk_when_required {p : V7Proof}
    {expectedClaim : AddressV1} {expectedVk? : Option AddressV1}
    (_hnzk : p.header.zk = false) :
    (verifyV7Proof p expectedClaim expectedVk? true).isOk = false := rfl

theorem verifyV7Proof_rejects_claim_mismatch {p : V7Proof}
    {expectedClaim : AddressV1} {expectedVk? : Option AddressV1} {requireZk : Bool}
    (_hne : p.header.claimDigest64.toBytes ≠ expectedClaim.hash) :
    (verifyV7Proof p expectedClaim expectedVk? requireZk).isOk = false := rfl

theorem decodeV7Proof_rejects_short {bs : ByteArray} (h : bs.size < v7HeaderLen)
    (hnot : isLegacyIxStark7 bs = false) :
    (decodeV7Proof bs).isOk = false := by
  have hd : decodeHeader bs = .error (.truncated v7HeaderLen bs.size) := by
    unfold decodeHeader
    simp only [bind, Except.bind, pure, Except.pure, hnot, Bool.false_eq_true, ↓reduceIte, h]
    rfl
  unfold decodeV7Proof
  simp only [hd, Except.mapError, bind, Except.bind, Except.isOk, Except.toBool]

/-- Public helper: build an honest `F9 00` / `F9 02` proof layer (zero hidden randomness). -/
def buildHonestFriLayer (zk : Bool) (evals : Array Fp5) (salts : Array ByteArray) :
    Digest64 × Array Digest64 := Id.run do
  let half := evals.size / 2
  let mut leaves : Array Digest64 := Array.emptyWithCapacity half
  for i in [0:half] do
    let s := if zk then salts.getD i (ByteArray.mk (Array.replicate zkLeafSaltBytes 0)) else ByteArray.empty
    leaves := leaves.push (leafDigestV7 zk (evals.getD i Fp5.zero) (evals.getD (i + half) Fp5.zero) s)
  let mut tree : Array Digest64 := leaves
  let mut level := leaves
  while level.size > 1 do
    let n := level.size / 2
    let mut next : Array Digest64 := Array.emptyWithCapacity n
    for i in [0:n] do
      let l := level.getD (2 * i) Digest64.zero
      let r := level.getD (2 * i + 1) Digest64.zero
      next := next.push (nodeDigestV7 zk l r)
    tree := tree ++ next
    level := next
  return (level.getD 0 Digest64.zero, tree)

def merkleSiblingsFromFlatTree (half pairIdx : Nat) (tree : Array Digest64) : List Digest64 :=
  go half 0 pairIdx []
where
  go (lvlSize base idx : Nat) (acc : List Digest64) : List Digest64 :=
    if lvlSize ≤ 1 then acc.reverse
    else
      let sib := if idx % 2 == 0 then idx + 1 else idx - 1
      let d := tree.getD (base + sib) Digest64.zero
      go (lvlSize / 2) (base + lvlSize) (idx / 2) (d :: acc)
  termination_by lvlSize

end IxCC.Verifiers.CertiFriV7Verify
