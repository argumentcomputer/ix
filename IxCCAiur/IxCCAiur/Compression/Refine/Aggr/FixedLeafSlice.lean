import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.ProofDes.Bridge
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBudget
import IxCCAiur.Compression.Refine.StarkVerifier.OodLoop

/-! # The slice selected by the fixed aggregation leaf

Read the two range endpoints as naturals, align both preamble lists
with the start index and recover the interval call and its cursor.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedLeafSlice

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate.Obs.Names
open StarkWire CompressWrapPure AggregatePure Refine.StarkVerifier
open FixedRangeEntry (Within)
open Refine.ProofDes (headersL roundL headersL_eq roundL_eq)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def roots := ["StarkVerifier::bytes8_le", "UInt64::to_field", "ProofDeserialize::read_count_at",
  «Lists::drop<ProofDeserialize::ShardHeader>», «Lists::drop<&Lists::Node<&Lists::Node<[Field; 3]>>>»,
  "Pcs::eg3_eq"]

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

/-- The tail of `FixedRangeEntry.Leaf` after sampling the batch challenges. -/
def Calls (s : Source F) (cs : List (Call F))
    (lo hi residual headers pinned z0 lch fch input : SourceValue F) (c t : Heap F) : Prop :=
    ∃ m1 m2 m3 m4 m5 m6 m7 start finish count pidx plen j hs ps total stop,
    Within s cs "StarkVerifier::bytes8_le" [lo, hi] c (.field 1) m1 ∧
    Within s cs "UInt64::to_field" [lo] m1 start m2 ∧
    Within s cs "UInt64::to_field" [hi] m2 finish m3 ∧
    evalBinOp .sub finish start = .ok count ∧
    Within s cs "ProofDeserialize::read_count_at" [pidx] m3 (.tuple [count, j]) m4 ∧
    Within s cs «Lists::drop<ProofDeserialize::ShardHeader>» [headers, start] m4 hs m5 ∧
    Within s cs «Lists::drop<&Lists::Node<&Lists::Node<[Field; 3]>>>» [pinned, start] m5 ps m6 ∧
    Within s cs "Aggregation::aggr_verify_range_fixed"
      [hs, ps, j, start, count, input, z0, lch, fch, .tuple [.field 0, .field 0, .field 0]]
      m6 (.tuple [total, stop]) m7 ∧
    evalBinOp .add pidx plen = .ok stop ∧
    Within s cs "Pcs::eg3_eq" [total, residual] m7 (.field 1) t

private theorem shared {s : Source F} {cs : List (Call F)} {name : String}
    {args : List (SourceValue F)} {h t : Heap F} {r : SourceValue F}
    (ok : check s = true) (ob : Within s cs name args h r t) (mem : name ∈ roots) :
    ∃ calls, ObsFn MultiStarkSource.Aggregate.W name args h r t calls := by
  obtain ⟨_, _, ob⟩ := ob
  exact ⟨_, obs_of_sharedCalls ok (List.mem_append_left _ mem) ob⟩

theorem headers_drop (a : Nat) (H : ShardHeaderList) :
    headersL (shardHeaderListDrop a H) = (headersL H).drop a := by
  induction a generalizing H <;> cases H <;> simp [shardHeaderListDrop, headersL, *]

theorem pins_drop (a : Nat) (N : OpenedRound) :
    roundL (openedRoundDrop a N) = (roundL N).drop a := by
  induction a generalizing N <;> cases N <;> simp [openedRoundDrop, roundL, *]

private theorem addShape {x y z : SourceValue F} (h : evalBinOp .add x y = .ok z) :
    ∃ a b : F, x = .field a ∧ y = .field b ∧ z = .field (a + b) := by
  cases x <;> cases y <;> simp [evalBinOp] at h
  subst z
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem endpoint {x : U64Bytes} (hx : U64Ok x) (top : x.b7 = 0) :
    glValBytes x = u64Nat x ∧ u64Nat x < 2 ^ 56 := by
  have lt : u64Nat x < 2 ^ 56 := by
    unfold U64Ok at hx
    simp only [u64Nat, WireBridge.u64Val]
    omega
  rw [CompressWrapSpec.glValBytes_eq_mod, u64BytesToNat_eq,
    Nat.mod_eq_of_lt (lt_trans lt (by decide : 2 ^ 56 < glPrime))]
  exact ⟨rfl, lt⟩

private theorem headerName :
    «Lists::drop<ProofDeserialize::ShardHeader>» =
      (Instance.mk "Lists::drop" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

private theorem pinName :
    «Lists::drop<&Lists::Node<&Lists::Node<[Field; 3]>>>» =
      (Instance.mk "Lists::drop" [listTy (listTy extTy)]).symbol := by
  decide +kernel

/-- The end check cancels the starting address. The eight count bytes
are included in the claimed field length. -/
theorem byteCount {idx len : F} {n : Nat} {u v : SourceValue F}
    (e : (Value.tuple [u, .field (idx + len)] : SourceValue F) =
      .tuple [v, .field (idx + 8 + (n : F))]) :
    u = v ∧ len = ((8 + n : Nat) : F) := by
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at e
  exact ⟨e.1, add_left_cancel (a := idx) (by simpa [add_assoc] using e.2)⟩

/-- The observed calls select a single interval of the decoded headers and
pinned openings. The result retains the exact call trace inclusion for
the recursive argument and sample bounds. -/
theorem result {s : Source F} {cs : List (Call F)} {c t : Heap F}
    {lo hi : U64Bytes} {res : ExtGl} {H : ShardHeaderList} {N : OpenedRound}
    {headers pinned z0 lch fch input : SourceValue F}
    (code : check s = true) (ulo : U64Ok lo) (uhi : U64Ok hi)
    (hh : Refine.RepShardHeaderList c H headers)
    (hn : Refine.RepOpenedRound c N pinned)
    (obs : Calls s cs (u64V lo) (u64V hi) (extV res) headers pinned z0 lch fch input c t) :
    let a := glValBytes lo
    let b := glValBytes hi
    u64BytesLe lo hi = 1 ∧ a ≤ b ∧ b < 2 ^ 56 ∧
    a ≤ (headersL H).length ∧ a ≤ (roundL N).length ∧
    ∃ (idx len : F) (hs ps total : SourceValue F) (m : Heap F),
      Refine.RepShardHeaderList c (shardHeaderListDrop a H) hs ∧
      Refine.RepOpenedRound c (openedRoundDrop a N) ps ∧
      Within s cs "ProofDeserialize::read_count_at" [.field idx]
        c (.tuple [natV (b - a), .field (idx + 8)]) c ∧
      Within s cs "Aggregation::aggr_verify_range_fixed"
        [hs, ps, .field (idx + 8), natV a, natV (b - a), input, z0, lch, fch,
          .tuple [.field 0, .field 0, .field 0]]
        c (.tuple [total, .field (idx + len)]) m ∧
      (∀ v, Refine.RepExt m v total → extEq v res = 1) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, start, finish, count, pidx, plen, j, hs, ps, total,
    stop, cmp, low, high, sub, read, dh, dp, interval, add, eq⟩ := obs
  obtain ⟨_, cmp⟩ := shared code cmp (by decide +kernel)
  obtain ⟨rfl, le⟩ := bytes8_le_refines ulo uhi cmp
  obtain ⟨_, low⟩ := shared code low (by decide +kernel)
  obtain ⟨l0, rfl, rfl⟩ := ProofDes.to_field_spec ulo low.erase
  obtain ⟨_, high⟩ := shared code high (by decide +kernel)
  obtain ⟨h0, rfl, rfl⟩ := ProofDes.to_field_spec uhi high.erase
  obtain ⟨elo, small⟩ := endpoint ulo l0
  obtain ⟨ehi, bound⟩ := endpoint uhi h0
  have canon : Canon (u64Nat lo) := lt_trans small (by decide : 2 ^ 56 < p)
  rw [u64BytesLe_eq_decide ulo uhi] at le
  have ordered : u64Nat lo ≤ u64Nat hi := by
    by_contra rev
    simp [rev, natV] at le
  dsimp only
  rw [elo, ehi, u64BytesLe_eq_decide ulo uhi]
  change Except.ok (.field ((u64Nat hi : F) - u64Nat lo) : SourceValue F) = _ at sub
  rw [← Nat.cast_sub ordered] at sub
  cases sub
  obtain ⟨idx, len, rfl, rfl, rfl⟩ := addShape add
  obtain ⟨_, read'⟩ := shared code read (by decide +kernel)
  obtain ⟨rfl, _, _, pair⟩ := ProofDes.read_count_at_shape read'.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
  obtain rfl := pair.2
  obtain ⟨_, dh⟩ := shared code dh (by decide +kernel)
  obtain ⟨_, dp⟩ := shared code dp (by decide +kernel)
  rw [headerName] at dh
  rw [pinName] at dp
  unfold Refine.RepShardHeaderList at hh
  unfold Refine.RepOpenedRound at hn
  obtain ⟨rfl, enoughH, head⟩ := drop_obs (.named "ProofDeserialize::ShardHeader" [])
    (u64Nat lo) canon hh dh
  obtain ⟨rfl, enoughP, pins⟩ := drop_obs (listTy (listTy extTy))
    (u64Nat lo) canon hn dp
  rw [headersL_eq, roundL_eq]
  refine ⟨by simp [ordered], ordered, bound, enoughH, enoughP, idx, len, hs, ps, total, _, ?_, ?_, read,
    interval, ?_⟩
  · unfold Refine.RepShardHeaderList
    rw [← headersL_eq, headers_drop, headersL_eq]
    exact head
  · unfold Refine.RepOpenedRound
    rw [← roundL_eq, pins_drop, roundL_eq]
    exact pins
  · rintro v ⟨rfl, _⟩
    obtain ⟨_, eq⟩ := shared code eq (by decide +kernel)
    obtain ⟨_, heq, _⟩ := Refine.Pcs.eg3_eq_refines eq.erase
    exact Refine.StarkVerifier.natV_eq_one (WireBridge.extEq_zero_or_one _ _) heq.symm

/-- info: 'Refine.Aggr.FixedLeafSlice.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedLeafSlice
