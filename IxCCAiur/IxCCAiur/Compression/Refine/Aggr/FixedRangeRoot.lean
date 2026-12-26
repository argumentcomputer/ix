import IxCCAiur.Compression.Refine.Aggr.FixedJoin
import IxCCAiur.Compression.Refine.Aggr.FixedPreamble
import IxCCAiur.Compression.Refine.Aggr.FixedRangeChallenge
import IxCCAiur.Compression.Refine.Aggr.FixedRangePolicy
import IxCCAiur.Compression.Refine.Aggr.FixedRootBalance
import IxCCAiur.Compression.Refine.Aggr.FixedRootClaim

/-! # Extracting a fixed 64-byte `B2M16` range root

The single recursive child binds a range statement. Its 64-byte batch
address selects the preamble used by the root. The policy checks,
challenges, balance and unique public claim all refer to those same
headers and messages. The range extends from zero through the full header
count. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedRangeRoot

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.Range (Preamble bchOf rangeLo64 rangeHi64 readPreambleLax readPreambleLax_wf)
open Refine.Aggr.B2M16 (AllowedParams64 ParseRangeOut64 parseRange64 parseRange64_valid
  b2m16Addr b2m16BytesToAddr b2m16StmtDigest)
open FixedRangeEntry (Within)
open CompressWrapSpec (ValidU64Bytes glValBytes_of_ltP)
open private move from IxCCAiur.Compression.Refine.Aggr.FixedJoin

structure Verified (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams64)
    (od : Digest32Words) (st : ParseRangeOut64) (pre : Preamble) : Prop where
  policy : FixedRangePolicy.Policy kb tbl pre
  inputs : FixedRangeChallenge.Inputs tbl pre
  lo : rangeLo64 st = 0
  hi : rangeHi64 st = shardHeaderListLen pre.headers
  challenges : (bchOf (FixedChild.sys kb) pre).ok = 1
  messages : (messagesAcc st.residual pre.messages (bchOf (FixedChild.sys kb) pre).lch
    (bchOf (FixedChild.sys kb) pre).fch).ok = 1
  zero : extIsZero (messagesAcc st.residual pre.messages (bchOf (FixedChild.sys kb) pre).lch
    (bchOf (FixedChild.sys kb) pre).fch).lastAcc = 1
  claim : ∃ c, batchClaims pre.headers = .cons c .nil ∧ u64ListLen c = 10 ∧
    aggrClaimField c 0 = 1 ∧ aggrClaimField c 1 = ap.verifyIdx ∧ aggrClaimDigest c 2 = od

def Result (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams64)
    (ad od : Digest32Words) : Prop :=
  ∃ (bs : ByteList) (preambleBytes : List UInt8) (pre : Preamble),
    ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
    (parseRange64 bs).ok = 1 ∧ FixedParent.Child kb ap ad true (b2m16StmtDigest bs) ∧
    preambleBytes.length ≤ 8 * callBound + 7 ∧
    b2m16BytesToAddr (ofBytes preambleBytes) = (parseRange64 bs).batchDigest ∧
    readPreambleLax 1 (ofBytes preambleBytes) = some pre ∧
    Verified kb tbl ap od (parseRange64 bs) pre

private theorem extendsHeap {s : Source F} {cs : List (Call F)} {name : String}
    {args : List (SourceValue F)} {h t : Heap F} {r : SourceValue F}
    (obs : Within s cs name args h r t) : Heap.Extends h t := by
  obtain ⟨_, _, call⟩ := obs
  exact call.heap_extends

private theorem endpoint {s : Source F} {cs : List (Call F)} {h t : Heap F}
    {x : U64Bytes} {n : Nat} (ok : FixedJoin.check s = true)
    (hx : ValidU64Bytes x) (cx : glLtPBytes x = 1) (hn : Canon n)
    (obs : Within s cs "UInt64::to_field" [u64V x] h (natV n) t) :
    glValBytes x = n := by
  obtain ⟨_, ev⟩ := move ok obs (by decide +kernel)
  obtain ⟨eq, bound⟩ := glValBytes_of_ltP hx cx
  have heq := (ProofDes.to_field_spec hx ev.erase).2.1.symm
  rw [← eq] at heq
  exact natCast_inj bound hn (Value.field.inj heq)

theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (code : FixedRangeEntry.check s = true) (helpers : FixedJoin.check s = true)
    (loader : FixedPreamble.check s = true) (program : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (idx : Canon ap.verifyIdx) (canon : WordsCanon od)
    (run : FixedRangeEntry.Root s ap ad (b2m16Addr kb.data.toList) (wordsV od) h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    Result kb tbl ap ad od := by
  obtain ⟨vk, a, b, c, lc, _, d, lo, hi, residual, headers, messages, pinned, keyResult,
    _, child, key, ⟨_, part, load⟩, m1, m2, m3, m4, m5, m6, m7, m8, m9, n,
    len, cnt, bounds, budget, low, high, pairs, widths, unseg,
    m10, m11, m12, m13, m14, m15, m16, m17, m18, z0, lv, fv, input, acc, claims, claim, digest,
    ⟨_, sub, challenge⟩, msgs, test, batch, onlyOne, width, channel, entry, readDigest, compare⟩ := run
  obtain ⟨bs, recursive, parsed, addr, rfl, rfl, rfl⟩ := FixedJoin.child kb child
  obtain ⟨bytes, pre, size, same, read, hh, hm, hp⟩ :=
    FixedPreamble.result loader (addr.mono (extendsHeap key)) load (bound.mono part)
  obtain ⟨rfl, policy⟩ := FixedRangePolicy.result program valid table read hh hm
    len cnt bounds budget low high pairs widths unseg
  obtain ⟨vl, vh, cl, ch⟩ := parseRange64_valid parsed
  have start := endpoint (n := 0) helpers vl cl (by unfold Canon; decide) low
  have finish := endpoint helpers vh ch (lt_of_le_of_lt policy.count (by decide)) high
  have x4 := ((extendsHeap len).trans (extendsHeap cnt)).trans
    ((extendsHeap bounds).trans (extendsHeap budget))
  have x6 := x4.trans ((extendsHeap low).trans (extendsHeap high))
  have x9 := (x6.trans (extendsHeap pairs)).trans ((extendsHeap widths).trans (extendsHeap unseg))
  have x10 := x9.trans challenge.heap_extends
  have x12 := x10.trans ((extendsHeap msgs).trans (extendsHeap test))
  obtain ⟨headersOk, _, pinsOk⟩ := readPreambleLax_wf read
  obtain ⟨row, single, ten, words⟩ := FixedRootClaim.result code headersOk
    (repShardHeaderList_mono x12 hh) idx canon batch onlyOne width channel entry readDigest compare
  have data : FixedRangeChallenge.Inputs tbl pre := by
    refine ⟨⟨headersOk, policy.count, policy.pairs, row, single, ten⟩, policy.table .nil, ?_⟩
    exact (Or.resolve_left pinsOk (by simp)).2
  obtain ⟨accepted, _, _, hl, hf, _, _⟩ := FixedRangeChallenge.result program valid table data
    (repShardHeaderList_mono x9 hh) (repBatchMessageList_mono x9 hm) (repOpenedRound_mono x9 hp)
    challenge (bound.mono sub) (samples.mono fun _ hx => sub hx)
  obtain ⟨ok, zero⟩ := FixedRootBalance.result program parsed
    (repBatchMessageList_mono x10 hm) hl hf msgs test
  exact ⟨bs, bytes, pre, vk, parsed, recursive, size, same, read,
    policy, data, start, finish, accepted, ok, zero, row, single, ten, words⟩

/-- info: 'Refine.Aggr.FixedRangeRoot.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRangeRoot
