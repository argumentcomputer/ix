import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E

/-! # `AcceptedSound` for fixed-key aggregation inner nodes

Proves `Ix.Cert.Aggr.Recursion.AcceptedSound` (and the matching
`MultiStarkAggrPcd.AggregateExecutionRelFor` / `AggrWitnessedRelFor` adapters) for
entry-gated fixed-key two-key aggregation systems — primarily under CertiFRI's weak
pinned verifier (`twoKeyRecSystemWeak` gated by `aggrEntryGate`), plus the matching
strong-verifier twin (`twoKeyEntryRecSystem`) reusing `FixedVerifiedNode.extract` and
`CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed`.

No `ChildKnowledgeAfter` hypothesis and no externally supplied child list is assumed:
for every accepted node with a valid extracted base-field witness (`twoKeyGood`), the
node's `MultiStark::ix_aggr` execution, canonical public digest pair `(ad, od)`,
valid `WidthROM` (`≤ 2^39`), 19-shape child slots (at most 2 per node), and concrete
recovered child `ByteNode`s (carrying `FixedChildBridge` weak/strong verifier gates
up to explicit B2M16 prefix collisions) are extracted directly from the node itself.

Both non-deterministic extraction side conditions remain explicit rather than hidden:
* compiler retention `retainedOkB (FixedVerifiedNode.frequent cs) linkA.cert` (discharged
  for every trace by the single static check `retainedOkB Refine.retainedNames linkA.cert`),
* the per-trace rejection-sampling bound `SampleBound 64 cs` (tracked via the explicit
  `traceOf` map and also isolated cleanly in the sampled-good `RecSystem` corollary).
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.EndToEnd.AcceptedSoundFixed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey encodeKey_of_decodeKey PinnedBatch)
open Ix.Cert.MultiStark (Fp baseToFp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionPcdIx Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd
  (AggregateExecutionRelFor AggrWitnessedRelFor familyGateWeak twoKeyVerifierWeak
   twoKeyRecSystemWeak leafFactsWithCap_max_iff vmChildStatement_of_withCap)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Refine (natV)
open Refine.Aggr (WordsCanon wordsV)
open Refine.Aggr.B2M16 (AllowedParams64 RepAddr64 allowedV64 allowedA64 b2m16Addr
  b2m16KeyDigest b2m16StmtDigest assertSameContextBase64 b2m16BytesToAddr_ofBytes)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys aggr_of_key vm_of_key)
open Refine.EndToEnd.CompiledIxVMAggrExecution
  (VerifiedNode checkEntry checkChildKey verifiedNode_of_entry_accepted
   entryClaimOk_eq_checkEntry)
open Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Lenient (SampleBound)
open Refine.Range (Collision64 JoinNode JoinOk64 b2m16BytesToAddr_hash)
open StarkWire CompressWrapPure AggregatePure WireBridge

/-! ## Public argument decoding from claims bytes -/

/-- Decode the two 8-word public digest arguments `[ad, od]` from a single-claim
encoded claims byte string. Returns `[]` on malformed claims bytes. -/
def claimArgsOf (cb : ByteArray) : List (SourceValue Fp) :=
  match Wire.decodeClaims cb with
  | some ⟨[c]⟩ =>
      let ws := (c.toList.map baseToFp).drop 2
      [.tuple ((ws.take 8).map Value.field), .tuple ((ws.drop 8).map Value.field)]
  | _ => []

private theorem map_field_ofFn_eq_wordsV (d : Digest8) :
    Value.tuple ((List.ofFn d).map Value.field) = wordsV (digest32OfDigest8 d) := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    wordsV, digest32OfDigest8, natV, ZMod.natCast_zmod_val]
  rfl

/-- Whenever `BoundClaim idx n ad od` holds, `claimArgsOf n.2.1` yields
`[wordsV ad, wordsV od]`. -/
theorem claimArgsOf_of_boundClaim {idx : Nat} {n : ByteNode} {ad od : Digest32Words}
    (h : BoundClaim idx n ad od) :
    claimArgsOf n.2.1 = [wordsV ad, wordsV od] := by
  obtain ⟨a, b, ⟨c, hc, hws⟩, rfl, rfl⟩ := h
  unfold claimArgsOf
  rw [hc]
  dsimp only
  rw [hws, claimFpOf_digestPair]
  simp only [List.drop_succ_cons, List.drop_zero]
  have ha : (List.ofFn a).length = 8 := List.length_ofFn
  have htake : (List.ofFn a ++ List.ofFn b).take 8 = List.ofFn a := by
    rw [List.take_append_of_le_length ha.le, List.take_of_length_le ha.le]
  have hdrop : (List.ofFn a ++ List.ofFn b).drop 8 = List.ofFn b := by
    rw [List.drop_append_of_le_length ha.le, List.drop_of_length_le ha.le, List.nil_append]
  rw [htake, hdrop, map_field_ofFn_eq_wordsV, map_field_ofFn_eq_wordsV]

/-! ## Child-slot specification, 19-shape recovery, and verifier-gate upgrade -/

/-- Specification of a concrete child `ByteNode` recovered for one `FixedParent.Child`
slot `(recursive, cd)` without assuming any external child list. -/
def SlotChildSpec (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words)
    (recursive : Bool) (cd : Digest32Words) (c : ByteNode) : Prop :=
  Refine.Aggr.FixedParent.Child kb ap ad recursive cd ∧
  if recursive then
    b2m16Addr c.1.data.toList = ap.selfVkAddr ∧ c.2.1.size = 160 ∧
    BoundClaim ap.aggrIdx c ad cd ∧
    (c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 → checkChildKey c.1 18 = true →
      verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true)
  else
    ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧ c.1 = kb ∧
    ∃ B : BatchProof, Refine.Aggr.FixedBatch.ReadFacts c.2.1 B ∧
      c.2.2 = Refine.Aggr.FixedBatch.encoded B ∧
      c.2.2.size = Refine.ProofDes.szBatch 1 B ∧
      (Refine.ProofDes.szBatch 1 B < 2 ^ 40 →
        verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true ∧
        ∃ d : Digest8, ClaimsFor8 ap.verifyIdx d c.2.1 ∧ cd = digest32OfDigest8 d ∧
          batchClaimsFp (pinnedBatchOf c.2.2).batch.preamble = [claimFp8 ap.verifyIdx d])

/-- Verifier-gate upgrade of a recovered child `ByteNode` under `StaticPolicy`:
recursive slots satisfy `RecursiveChildGates` up to an explicit two-element B2M16 prefix
collision against `vkA`, and leaf slots satisfy `LeafChildGates`. -/
def SlotChildGates (kA kV : Key) (idxA idxV : Nat) (kb vkA : ByteArray)
    (ad : Digest32Words) (recursive : Bool) (cd : Digest32Words) (c : ByteNode) : Prop :=
  if recursive then
    b2m16Addr c.1.data.toList = b2m16Addr vkA.data.toList ∧
    BoundClaim idxA c ad cd ∧
    (Collision64 [ofBytes c.1.data.toList, ofBytes vkA.data.toList] ∨
      RecursiveChildGates kA kV idxA vkA ad cd c)
  else
    LeafChildGates kA kV idxV kb cd c

/-- Every `FixedParent.Child` yields a concrete child `ByteNode` satisfying `SlotChildSpec`. -/
theorem recover_slotChild {kb : ByteArray} {ap : AllowedParams64} {ad cd : Digest32Words}
    {recursive : Bool} (h : Refine.Aggr.FixedParent.Child kb ap ad recursive cd) :
    ∃ c : ByteNode, SlotChildSpec kb ap ad recursive cd c := by
  cases recursive with
  | false =>
    obtain ⟨hdig, c, B, hread, hsize, hweak⟩ := h
    exact ⟨(kb, c, Refine.Aggr.FixedBatch.encoded B), ⟨hdig, c, B, hread, hsize, hweak⟩,
      hdig, rfl, B, hread, rfl, hsize, hweak⟩
  | true =>
    obtain ⟨k, c, p, hdig, hcsize, hclaim, hweak⟩ := h
    exact ⟨(k, c, p), ⟨k, c, p, hdig, hcsize, hclaim, hweak⟩, hdig, hcsize, hclaim, hweak⟩

private theorem byteArray_eq_of_ofBytes_eq {a b : ByteArray}
    (h : ofBytes a.data.toList = ofBytes b.data.toList) : a = b := by
  have hlist : ∀ xs ys : List UInt8, ofBytes xs = ofBytes ys → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys he
      cases ys with
      | nil => rfl
      | cons _ _ => cases he
    | cons x xs ih =>
      intro ys he
      cases ys with
      | nil => cases he
      | cons y ys =>
        simp only [ofBytes, ByteList.cons.injEq] at he
        exact congrArg₂ List.cons (UInt8.ext he.1) (ih ys he.2)
  exact ByteArray.ext (Array.ext' (hlist a.data.toList b.data.toList h))

/-- Upgrade `SlotChildSpec` to `SlotChildGates` on the exact same child node `c`
under `StaticPolicy` once the allowed blob matches `blob`. -/
theorem slotChildSpec_to_gates {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {recursive : Bool} {cd : Digest32Words} {c : ByteNode}
    (h : SlotChildSpec kb (params blob) (b2m16KeyDigest blob) recursive cd c) :
    SlotChildGates kA kV idxA idxV kb vkA (b2m16KeyDigest blob) recursive cd c := by
  rcases h with ⟨_, hbody⟩
  cases recursive with
  | false =>
    obtain ⟨_, hkb, B, hread, henc, hsize, hweak⟩ := hbody
    refine ⟨hkb, vm_of_key P.pins (hkb.trans (encodeKey_of_decodeKey P.decV).symm),
      B, hread, henc, hsize, fun hfit => ?_⟩
    obtain ⟨hw, d, hcl, hod, hpre⟩ := hweak hfit
    rw [P.idxV_eq] at hcl hpre
    have hdecC : decodeKey c.1 = some kV := hkb ▸ P.decV
    obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weak hdecC P.rootV_eq hw
    refine ⟨hw, hfgw, hpol, ⟨d, hcl, hod, hpre⟩, ?_⟩
    rintro (hdom | hdeg)
    · have hs := verifyBatchBytesPinned_of_weak_domain hdecC hw hdom
      exact ⟨hs, familyGate_of_pinned hdecC P.rootV_eq hs⟩
    · have hs := verifyBatchBytesPinned_of_weak_log23 hdecC hw hdeg
      exact ⟨hs, familyGate_of_pinned hdecC P.rootV_eq hs⟩
  | true =>
    obtain ⟨hdig, hcsize, hclaim, hweak⟩ := hbody
    rw [P.pinA] at hdig
    rw [P.idxA_eq] at hclaim
    refine ⟨hdig, hclaim, ?_⟩
    by_cases hk : c.1 = vkA
    · right
      refine ⟨hk, hcsize, aggr_of_key P.pins (hk.trans (encodeKey_of_decodeKey P.decA).symm),
        hclaim, fun hp => ?_⟩
      have hw := hweak (hk ▸ P.vkASize) hp (hk ▸ P.chkA)
      have hdecC : decodeKey c.1 = some kA := hk ▸ P.decA
      obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weak hdecC P.rootA_eq hw
      have hentry := checkEntry_of_bound_weak hdecC hw hclaim
      refine ⟨hw, hfgw, hpol, hentry, ?_⟩
      rintro (hdom | hdeg)
      · have hs := verifyBatchBytesPinned_of_weak_domain hdecC hw hdom
        exact ⟨hs, familyGate_of_pinned hdecC P.rootA_eq hs⟩
      · have hs := verifyBatchBytesPinned_of_weak_log23 hdecC hw hdeg
        exact ⟨hs, familyGate_of_pinned hdecC P.rootA_eq hs⟩
    · left
      exact ⟨ofBytes c.1.data.toList, by simp, ofBytes vkA.data.toList, by simp,
        fun he => hk (byteArray_eq_of_ofBytes_eq he), b2m16BytesToAddr_hash (by
          rw [b2m16BytesToAddr_ofBytes, b2m16BytesToAddr_ofBytes]; exact hdig)⟩

/-- Exact per-shape child-slot list (`recursive : Bool`, `childDigest : Digest32Words`)
for all 19 aggregation shapes `0..18`, matching `FixedRangeExecution.Observed`. -/
def ObservedSlots (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    (ap : AllowedParams64) (ad od : Digest32Words) (calls : List (Call Fp))
    (shape : Nat) (slots : List (Bool × Digest32Words)) : Prop :=
  match shape with
  | 0 => slots = [(false, od)] ∧ Refine.Aggr.FixedParent.Child kb ap ad false od
  | 1 => slots = [(true, od)] ∧ Refine.Aggr.FixedParent.Child kb ap ad true od
  | 2 | 6 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(false, b2m16KeyDigest l), (false, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest r) ∧
      (Refine.Aggr.FixedPair.context l).ok = 1 ∧ (Refine.Aggr.FixedPair.context r).ok = 1 ∧
      (Refine.Aggr.FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context o).ctx = 1
  | 3 | 7 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(false, b2m16KeyDigest l), (true, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest r) ∧
      (Refine.Aggr.FixedPair.context l).ok = 1 ∧ (Refine.Aggr.FixedPair.context r).ok = 1 ∧
      (Refine.Aggr.FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context o).ctx = 1
  | 4 | 8 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(true, b2m16KeyDigest l), (false, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest r) ∧
      (Refine.Aggr.FixedPair.context l).ok = 1 ∧ (Refine.Aggr.FixedPair.context r).ok = 1 ∧
      (Refine.Aggr.FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context o).ctx = 1
  | 5 | 9 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(true, b2m16KeyDigest l), (true, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest r) ∧
      (Refine.Aggr.FixedPair.context l).ok = 1 ∧ (Refine.Aggr.FixedPair.context r).ok = 1 ∧
      (Refine.Aggr.FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (Refine.Aggr.FixedPair.context l).ctx
        (Refine.Aggr.FixedPair.context o).ctx = 1
  | 10 => slots = [] ∧ Refine.Aggr.FixedRangeLeaf.Result kb tbl ap.ixvmVkAddr od
  | 11 =>
    ∃ j : JoinNode, od = b2m16StmtDigest j.outBytes ∧
      slots = [(true, b2m16StmtDigest j.leftBytes), (true, b2m16StmtDigest j.rightBytes)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16StmtDigest j.leftBytes) ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16StmtDigest j.rightBytes) ∧
      JoinOk64 j j.leftBytes j.rightBytes
  | 12 =>
    Refine.Aggr.FixedRangeRoot.Result kb tbl ap ad od ∧
    ∃ bs : ByteList, slots = [(true, b2m16StmtDigest bs)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16StmtDigest bs)
  | 13 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(false, b2m16KeyDigest l), (false, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest r)
  | 14 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(true, b2m16KeyDigest l), (false, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad false (b2m16KeyDigest r)
  | 15 | 16 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      slots = [(true, b2m16KeyDigest l), (true, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad true (b2m16KeyDigest r)
  | 17 =>
    ∃ (o : List UInt8) (sys claim : SourceValue Fp) (m' n' : Heap Fp) (ext : List (Call Fp)),
      od = b2m16KeyDigest o ∧
      ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m' claim n' ext ∧
      ext ⊆ calls ∧
      ∃ (u v : Heap Fp) (b vk entry ins outs opt : SourceValue Fp) (cs' : List (Call Fp)),
        MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
        ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
          (.tuple [vk, entry, ins, outs, opt]) v cs' ∧
        cs' ⊆ calls ∧
        ((opt = .construct "Aggregation::AggrOptBridge" "NoBridge" [] ∧ slots = []) ∨
          ((∃ spec binding target codec cert,
            opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
              [spec, binding, target, codec, cert]) ∧
            ∃ (kind : Bool) (bytes : List UInt8),
              slots = [(kind, b2m16KeyDigest bytes)] ∧
              Refine.Aggr.FixedParent.Child kb ap ad kind (b2m16KeyDigest bytes)))
  | 18 =>
    ∃ (lb rb : Bool) (l r o : List UInt8), od = b2m16KeyDigest o ∧
      slots = [(lb, b2m16KeyDigest l), (rb, b2m16KeyDigest r)] ∧
      Refine.Aggr.FixedParent.Child kb ap ad lb (b2m16KeyDigest l) ∧
      Refine.Aggr.FixedParent.Child kb ap ad rb (b2m16KeyDigest r)
  | _ => False

/-- Every `FixedRangeExecution.Observed` execution determines an `ObservedSlots` list
of length at most `2` along with the exact controller `ObsFn` call. -/
theorem observedSlots_of_observed {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)}
    (obs : Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs) :
    ∃ (blob' : List UInt8) (shape : Nat) (vAddr aAddr : SourceValue Fp) (m : Heap Fp) (calls : List (Call Fp))
      (slots : List (Bool × Digest32Words)),
      blob'.length = 144 ∧ ad = b2m16KeyDigest blob' ∧
      Refine.Canon (indexAt blob' 64) ∧ Refine.Canon (indexAt blob' 136) ∧
      shape < 19 ∧ calls ⊆ cs ∧
      RepAddr64 m (allowedV64 blob') vAddr ∧ RepAddr64 m (allowedA64 blob') aAddr ∧
      (⟨Refine.Aggr.FixedEntry.name shape,
        Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (wordsV od), m⟩ : Call Fp) ∈ cs ∧
      ObsFn s.world (Refine.Aggr.FixedEntry.name shape)
        (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (wordsV od)) m r t calls ∧
      slots.length ≤ 2 ∧
      ObservedSlots s kb tbl (params blob') ad od calls shape slots := by
  obtain ⟨blob', hlen, had, hvi, hai, shape, vAddr, aAddr, m, calls, hlt, hsub, hvAddr, haAddr, hmem, hobs,
    hwhole, hrange, hbind⟩ := obs
  refine ⟨blob', shape, vAddr, aAddr, m, calls, ?_⟩
  interval_cases shape
  · exact ⟨[(false, od)], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
      rfl, hwhole (by omega)⟩
  · exact ⟨[(true, od)], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
      rfl, hwhole (by omega)⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(false, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(false, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(false, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(false, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · obtain ⟨l, r', o, ho, hl, hr, hctx⟩ := hwhole (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr, hctx⟩
  · exact ⟨[], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
      rfl, hrange (by omega) (by omega)⟩
  · obtain ⟨j, hj, hl, hr, hok⟩ := hrange (by omega) (by omega)
    exact ⟨[(true, b2m16StmtDigest j.leftBytes), (true, b2m16StmtDigest j.rightBytes)], hlen, had, hvi, hai,
      by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp, j, hj, rfl, hl, hr, hok⟩
  · have hres := hrange (by omega) (by omega)
    have ⟨bs, _, _, _, _, hch, _⟩ := hres
    exact ⟨[(true, b2m16StmtDigest bs)], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
      hres, bs, rfl, hch⟩
  · obtain ⟨l, r', o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨[(false, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr⟩
  · obtain ⟨l, r', o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (false, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr⟩
  · obtain ⟨l, r', o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr⟩
  · obtain ⟨l, r', o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨[(true, b2m16KeyDigest l), (true, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, l, r', o, ho, rfl, hl, hr⟩
  · obtain ⟨o, sys, claim, m', n', ext, ho, hver, hext,
      u, v, b, vk, entry, ins, outs, opt, cs', hstr, hparse, hcs', hbr⟩ := hbind (by omega)
    rcases hbr with hno | ⟨hsome, kind, bytes, hch⟩
    · exact ⟨[], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
        o, sys, claim, m', n', ext, ho, hver, hext,
        u, v, b, vk, entry, ins, outs, opt, cs', hstr, hparse, hcs', .inl ⟨hno, rfl⟩⟩
    · exact ⟨[(kind, b2m16KeyDigest bytes)], hlen, had, hvi, hai, by omega, hsub, hvAddr, haAddr, hmem, hobs, by simp,
        o, sys, claim, m', n', ext, ho, hver, hext,
        u, v, b, vk, entry, ins, outs, opt, cs', hstr, hparse, hcs',
        .inr ⟨hsome, kind, bytes, rfl, hch⟩⟩
  · obtain ⟨lb, rb, l, r', o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨[(lb, b2m16KeyDigest l), (rb, b2m16KeyDigest r')], hlen, had, hvi, hai, by omega,
      hsub, hvAddr, haAddr, hmem, hobs, by simp, lb, rb, l, r', o, ho, rfl, hl, hr⟩

/-- Every slot listed in `ObservedSlots` is backed by a `FixedParent.Child`. -/
theorem observedSlots_all_child {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ap : AllowedParams64} {ad od : Digest32Words}
    {calls : List (Call Fp)} {shape : Nat} {slots : List (Bool × Digest32Words)}
    (h : ObservedSlots s kb tbl ap ad od calls shape slots) :
    ∀ sl ∈ slots, Refine.Aggr.FixedParent.Child kb ap ad sl.1 sl.2 := by
  by_cases hlt : shape < 19
  · interval_cases shape
    · rcases h with ⟨rfl, hc⟩; rintro sl hsl; cases List.mem_singleton.mp hsl; exact hc
    · rcases h with ⟨rfl, hc⟩; rintro sl hsl; cases List.mem_singleton.mp hsl; exact hc
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · rcases h with ⟨rfl, _⟩; intro sl hsl; cases hsl
    · obtain ⟨_, _, rfl, hl, hr, _⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, rfl, hc⟩ := h
      rintro sl hsl; cases List.mem_singleton.mp hsl; exact hc
    · obtain ⟨_, _, _, _, rfl, hl, hr⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, rfl, hl, hr⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := h
      rcases hbr with ⟨_, rfl⟩ | ⟨_, _, _, rfl, hc⟩
      · intro sl hsl; cases hsl
      · rintro sl hsl; cases List.mem_singleton.mp hsl; exact hc
    · obtain ⟨_, _, _, _, _, _, rfl, hl, hr⟩ := h
      rintro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl <;> assumption
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
    rw [hn, Nat.add_comm 19 n] at h
    exact False.elim h

/-- Recover concrete child `ByteNode`s matching every slot of `ObservedSlots` pairwise. -/
theorem observedSlots_recover_children {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ap : AllowedParams64} {ad od : Digest32Words}
    {calls : List (Call Fp)} {shape : Nat} {slots : List (Bool × Digest32Words)}
    (h : ObservedSlots s kb tbl ap ad od calls shape slots) :
    ∃ children : List ByteNode,
      List.Forall₂ (fun sl c => SlotChildSpec kb ap ad sl.1 sl.2 c) slots children := by
  have hall := observedSlots_all_child h
  clear h
  induction slots with
  | nil => exact ⟨[], .nil⟩
  | cons sl rest ih =>
    obtain ⟨c, hc⟩ := recover_slotChild (hall sl List.mem_cons_self)
    obtain ⟨cs, hcs⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact ⟨c :: cs, .cons hc hcs⟩

/-- Full observed child-slot relation connecting a `FixedRangeExecution.Observed`
execution to its recovered concrete child `ByteNode` list. -/
def FixedObservedChildren (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    (ad od : Digest32Words) (r : SourceValue Fp) (t : Heap Fp)
    (cs : List (Call Fp)) (children : List ByteNode) : Prop :=
  Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs ∧
  ∃ (blob' : List UInt8) (shape : Nat) (vAddr aAddr : SourceValue Fp) (m : Heap Fp) (calls : List (Call Fp))
    (slots : List (Bool × Digest32Words)),
    blob'.length = 144 ∧ ad = b2m16KeyDigest blob' ∧
    Refine.Canon (indexAt blob' 64) ∧ Refine.Canon (indexAt blob' 136) ∧
    shape < 19 ∧ calls ⊆ cs ∧
    RepAddr64 m (allowedV64 blob') vAddr ∧ RepAddr64 m (allowedA64 blob') aAddr ∧
    (⟨Refine.Aggr.FixedEntry.name shape,
      Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (wordsV od), m⟩ : Call Fp) ∈ cs ∧
    ObsFn s.world (Refine.Aggr.FixedEntry.name shape)
      (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (wordsV od)) m r t calls ∧
    slots.length ≤ 2 ∧
    ObservedSlots s kb tbl (params blob') ad od calls shape slots ∧
    List.Forall₂ (fun sl c => SlotChildSpec kb (params blob') ad sl.1 sl.2 c) slots children

/-- Recover a concrete child `ByteNode` list from `FixedRangeExecution.Observed`. -/
theorem recover_children_of_observed {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)}
    (obs : Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs) :
    ∃ children : List ByteNode, FixedObservedChildren s kb tbl ad od r t cs children := by
  obtain ⟨blob', shape, vAddr, aAddr, m, calls, slots, hlen, had, hvi, hai, hlt, hsub, hvAddr, haAddr, hmem, hobs,
    hslen, hslots⟩ := observedSlots_of_observed obs
  obtain ⟨children, hrel⟩ := observedSlots_recover_children hslots
  exact ⟨children, obs, blob', shape, vAddr, aAddr, m, calls, slots, hlen, had, hvi, hai, hlt, hsub, hvAddr, haAddr,
    hmem, hobs, hslen, hslots, hrel⟩

/-- Every `FixedObservedChildren` list has length at most `2` (bounded fanout `B = 2`). -/
theorem fixedObservedChildren_length_le_two {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)} {children : List ByteNode}
    (h : FixedObservedChildren s kb tbl ad od r t cs children) :
    children.length ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslen, _, hrel⟩ := h
  rw [← hrel.length_eq]
  exact hslen

/-- Upgrade `FixedObservedChildren` at `ad = b2m16KeyDigest blob` under `StaticPolicy` to
pairwise `SlotChildGates` (via `FixedChildBridge`), up to an explicit two-element
B2M16 prefix collision on the allowed blob. -/
theorem fixedObservedChildren_to_gates {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {ad od : Digest32Words} {r : SourceValue Fp} {t : Heap Fp}
    {cs : List (Call Fp)} {children : List ByteNode}
    (had : ad = b2m16KeyDigest blob)
    (h : FixedObservedChildren s kb tbl ad od r t cs children) :
    (∃ blob' : List UInt8, blob'.length = 144 ∧ b2m16KeyDigest blob = b2m16KeyDigest blob' ∧
      Collision64 [ofBytes blob, ofBytes blob']) ∨
    ∃ (shape : Nat) (vAddr aAddr : SourceValue Fp) (m : Heap Fp) (calls : List (Call Fp))
      (slots : List (Bool × Digest32Words)),
      shape < 19 ∧ calls ⊆ cs ∧
      RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
      ObsFn s.world (Refine.Aggr.FixedEntry.name shape)
        (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob (wordsV od)) m r t calls ∧
      slots.length ≤ 2 ∧
      ObservedSlots s kb tbl (params blob) (b2m16KeyDigest blob) od calls shape slots ∧
      List.Forall₂
        (fun sl c => SlotChildGates kA kV idxA idxV kb vkA (b2m16KeyDigest blob) sl.1 sl.2 c)
        slots children := by
  subst ad
  obtain ⟨_, blob', shape, vAddr, aAddr, m, calls, slots, hlen, hdig, _, _, hlt, hsub, hvAddr, haAddr, _, hobs,
    hslen, hslots, hrel⟩ := h
  rcases align_bytes hdig with hcol | rfl
  · exact .inl ⟨blob', hlen, hdig, hcol⟩
  · refine .inr ⟨shape, vAddr, aAddr, m, calls, slots, hlt, hsub, hvAddr, haAddr, hobs, hslen, hslots, ?_⟩
    exact hrel.imp (fun _ _ hs => slotChildSpec_to_gates P hs)

/-- Classical choice of the recovered child `ByteNode` list for one observed step. -/
noncomputable def childrenOfObserved {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)}
    (obs : Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs) : List ByteNode :=
  Classical.choose (recover_children_of_observed obs)

theorem childrenOfObserved_spec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)}
    (obs : Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs) :
    FixedObservedChildren s kb tbl ad od r t cs (childrenOfObserved obs) :=
  Classical.choose_spec (recover_children_of_observed obs)

/-- Classical choice of the recovered child `ByteNode` list for one `NodeStep`. -/
noncomputable def childrenOfStep {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA : Nat} {n : ByteNode}
    (step : NodeStep s kb tbl idxA n) : List ByteNode :=
  childrenOfObserved step.obs

theorem childrenOfStep_spec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA : Nat} {n : ByteNode}
    (step : NodeStep s kb tbl idxA n) :
    FixedObservedChildren s kb tbl step.ad step.od step.r step.t step.cs (childrenOfStep step) :=
  childrenOfObserved_spec step.obs

theorem childrenOfStep_length_le_two {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA : Nat} {n : ByteNode}
    (step : NodeStep s kb tbl idxA n) :
    (childrenOfStep step).length ≤ 2 :=
  fixedObservedChildren_length_le_two (childrenOfStep_spec step)

/-! ## Inner-node witness relations -/

/-- Inner-node witness specification for a fixed-key `MultiStark::ix_aggr` node against
its recovered child list `children`. Tracks both retention (`retainedOkB`) and the
per-trace sampling condition (`SampleBound 64`) explicitly. -/
def FixedInnerWitnessed (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    {idA : String → Except String Nat}
    (certA : CompiledCertOf s "MultiStark::ix_aggr" idA)
    (kA kV : Key) (idxA : Nat) (n : ByteNode) (children : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
  ∃ ad od r t cs,
    BoundClaim idxA n ad od ∧
    ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
    (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
      CallsInROM (certA.compiled.traceROM rom) cs) ∧
    children.length ≤ 2 ∧
    ((retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = true ∧
      Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
      ((SampleBound 64 cs ∧ FixedObservedChildren s kb tbl ad od r t cs children) ∨
       (¬ SampleBound 64 cs ∧ children = []))) ∨
     (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∧ children = []))

/-- Inner-node witness specification once the static retention check
`retainedOkB Refine.retainedNames linkA.cert = true` has been discharged. -/
def FixedInnerWitnessedRetained (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (idxA : Nat) (n : ByteNode) (children : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
  ∃ ad od r t cs,
    BoundClaim idxA n ad od ∧
    ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
    Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
    children.length ≤ 2 ∧
    ((SampleBound 64 cs ∧ FixedObservedChildren s kb tbl ad od r t cs children) ∨
     (¬ SampleBound 64 cs ∧ children = []))

/-- Strict inner-node witness specification with no retention or sampling failure
disjunct: `ObsFn`, `FixedParent.Execution`, `SampleBound 64`, and
`FixedObservedChildren` all hold simultaneously. -/
def FixedInnerWitnessedStrict (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (idxA : Nat) (n : ByteNode) (children : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
  ∃ ad od r t cs,
    BoundClaim idxA n ad od ∧
    ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
    Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
    SampleBound 64 cs ∧
    FixedObservedChildren s kb tbl ad od r t cs children

/-- Call-trace-indexed child relation matching `MultiStarkAggrPcd.AggregateExecutionRelFor`
and `AggrWitnessedRelFor`. -/
def FixedExecChildren (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    {idA : String → Except String Nat}
    (certA : CompiledCertOf s "MultiStark::ix_aggr" idA)
    (cs : List (Call Fp)) (children : List ByteNode) : Prop :=
  (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
    CallsInROM (certA.compiled.traceROM rom) cs) ∧
  children.length ≤ 2 ∧
  ((retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = true ∧
    SampleBound 64 cs ∧
    ∃ ad od r t,
      ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
      FixedObservedChildren s kb tbl ad od r t cs children) ∨
   ((retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∨
     ¬ SampleBound 64 cs) ∧ children = []))

/-- `FixedExecChildren` once static retention `retainedOkB Refine.retainedNames certA = true`
holds. -/
def FixedExecChildrenRetained (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    (cs : List (Call Fp)) (children : List ByteNode) : Prop :=
  (∃ ad od r t, Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs) ∧
  children.length ≤ 2 ∧
  ((SampleBound 64 cs ∧
    ∃ ad od r t,
      ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
      FixedObservedChildren s kb tbl ad od r t cs children) ∨
   (¬ SampleBound 64 cs ∧ children = []))

/-- Node-step witness specification directly matching
`CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` /
`CompiledIxVMAggrExecutionWeak.observations_of_deployed_fixedWeak`. -/
def FixedStepWitnessed (s : Generic.Source Fp) (kb : ByteArray) (tbl : FlatIxvmTables)
    {idA : String → Except String Nat}
    (certA : CompiledCertOf s "MultiStark::ix_aggr" idA)
    (kA kV : Key) (idxA : Nat) (n : ByteNode) (children : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
  children.length ≤ 2 ∧
  ((∃ step : NodeStep s kb tbl idxA n,
      FixedObservedChildren s kb tbl step.ad step.od step.r step.t step.cs children) ∨
   ((∃ cs : List (Call Fp),
      retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∨
      ¬ SampleBound 64 cs) ∧ children = []))

theorem fixedInnerWitnessed_to_retained {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    {kA kV : Key} {idxA : Nat} {n : ByteNode} {children : List ByteNode}
    (hret : retainedOkB Refine.retainedNames certA = true)
    (h : FixedInnerWitnessed s kb tbl certA kA kV idxA n children) :
    FixedInnerWitnessedRetained s kb tbl kA kV idxA n children := by
  obtain ⟨hA, ad, od, r, t, cs, hclaim, hobs, _, hlen, hcase⟩ := h
  have hr := retainedOkB_frequent_of_all hret cs
  rcases hcase with ⟨_, hexec, hs⟩ | ⟨hrf, _⟩
  · exact ⟨hA, ad, od, r, t, cs, hclaim, hobs, hexec, hlen, hs⟩
  · rw [hr] at hrf; cases hrf

/-! ## Self-contained selector construction and weak `AcceptedSound` -/

/-- Per-node specification of `read`, `traceOf`, and `children` on a `VerifiedNodeWeak`. -/
def FixedWeakNodeSpec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA : Nat} {idA : String → Except String Nat}
    (certA : CompiledCertOf s "MultiStark::ix_aggr" idA)
    (children : ByteNode → List ByteNode)
    (read : StepMap s kb tbl idxA)
    (traceOf : ByteNode → Option (List (Call Fp)))
    (m : ByteNode) : Prop :=
  ∃ ad od r t cs,
    traceOf m = some cs ∧
    BoundClaim idxA m ad od ∧
    ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
    (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
      CallsInROM (certA.compiled.traceROM rom) cs) ∧
    ((retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = true ∧
      Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
      ((SampleBound 64 cs ∧
        ∃ step : NodeStep s kb tbl idxA m,
          read m = some step ∧ step.ad = ad ∧ step.od = od ∧
          step.r = r ∧ step.t = t ∧ step.cs = cs ∧
          FixedObservedChildren s kb tbl ad od r t cs (children m)) ∨
       (¬ SampleBound 64 cs ∧ read m = none ∧ children m = []))) ∨
     (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∧
      read m = none ∧ children m = []))

/-- Propositional contract satisfied by a log-indexed fixed-key selector
`(children, read, traceOf)` over `VerifiedNodeWeak`. -/
structure FixedWeakSelectorSpec {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat} {blob : List UInt8}
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (read : Log ByteAns → StepMap s kb tbl idxA)
    (traceOf : Log ByteAns → ByteNode → Option (List (Call Fp))) : Prop where
  children_eq : ∀ l m, children l m =
    match read l m with | some step => childrenOfStep step | none => []
  read_sound : ∀ l m, (read l m).isSome = true → VerifiedNodeWeak idxA l m hvA hvV
  unverified_none : ∀ l m, ¬ VerifiedNodeWeak idxA l m hvA hvV →
    read l m = none ∧ traceOf l m = none ∧ children l m = []
  verified_spec : ∀ l m, VerifiedNodeWeak idxA l m hvA hvV →
    FixedWeakNodeSpec linkA.cert (children l) (read l) (traceOf l) m
  children_le_two : ∀ l m, (children l m).length ≤ 2
  children_of_not_aggr : ∀ l m, ¬ IsAggrNode kA kV m → children l m = []
  extract_tree_spec : ∀ l {d : Nat} {n : ByteNode} {od : Digest32Words},
    TreeClosed (kb := kb) (read l) vkA blob d n od →
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read l m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)

/-- Bundled log-indexed fixed-key selector `(children, read, traceOf)` over
`VerifiedNodeWeak`, together with its specification `FixedWeakSelectorSpec`. -/
def FixedWeakSelector {s : Generic.Source Fp} (kb : ByteArray)
    (tbl : FlatIxvmTables) {idxA : Nat} (vkA : ByteArray) (idxV : Nat) (blob : List UInt8)
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA) : Type :=
  { t : (Log ByteAns → ByteNode → List ByteNode) ×
        (Log ByteAns → StepMap s kb tbl idxA) ×
        (Log ByteAns → ByteNode → Option (List (Call Fp))) //
    FixedWeakSelectorSpec (vkA := vkA) (idxV := idxV) (blob := blob)
      hvA hvV linkA t.1 t.2.1 t.2.2 }

/-- Concrete child-list selector map `(l, m) ↦ children`. -/
def FixedWeakSelector.children {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    Log ByteAns → ByteNode → List ByteNode :=
  sel.1.1

/-- Extracted `StepMap` reader for each log `l`. -/
def FixedWeakSelector.read {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    Log ByteAns → StepMap s kb tbl idxA :=
  sel.1.2.1

/-- Extracted call trace map for each log `l` and node `m`. -/
def FixedWeakSelector.traceOf {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    Log ByteAns → ByteNode → Option (List (Call Fp)) :=
  sel.1.2.2

/-- Bundled propositional contract of `sel`. -/
theorem FixedWeakSelector.spec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    FixedWeakSelectorSpec (vkA := vkA) (idxV := idxV) (blob := blob)
      hvA hvV linkA sel.children sel.read sel.traceOf :=
  sel.2

theorem FixedWeakSelector.children_eq {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, sel.children l m =
      match sel.read l m with | some step => childrenOfStep step | none => [] :=
  sel.spec.children_eq

theorem FixedWeakSelector.read_sound {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, (sel.read l m).isSome = true → VerifiedNodeWeak idxA l m hvA hvV :=
  sel.spec.read_sound

theorem FixedWeakSelector.unverified_none {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, ¬ VerifiedNodeWeak idxA l m hvA hvV →
      sel.read l m = none ∧ sel.traceOf l m = none ∧ sel.children l m = [] :=
  sel.spec.unverified_none

theorem FixedWeakSelector.verified_spec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, VerifiedNodeWeak idxA l m hvA hvV →
      FixedWeakNodeSpec linkA.cert (sel.children l) (sel.read l) (sel.traceOf l) m :=
  sel.spec.verified_spec

theorem FixedWeakSelector.children_le_two {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, (sel.children l m).length ≤ 2 :=
  sel.spec.children_le_two

theorem FixedWeakSelector.children_of_not_aggr {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l m, ¬ IsAggrNode kA kV m → sel.children l m = [] :=
  sel.spec.children_of_not_aggr

theorem FixedWeakSelector.extract_tree_spec {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idxA idxV : Nat} {vkA : ByteArray} {blob : List UInt8}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    ∀ l {d : Nat} {n : ByteNode} {od : Digest32Words},
      TreeClosed (kb := kb) (sel.read l) vkA blob d n od →
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m step, sel.read l m = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) :=
  sel.spec.extract_tree_spec

private theorem exists_fixedWeakEntry {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) (m : ByteNode) :
    ∃ p : Option (NodeStep s kb tbl idxA m) × Option (List (Call Fp)),
      (p.1.isSome = true → VerifiedNodeWeak idxA l m hvA hvV) ∧
      (¬ VerifiedNodeWeak idxA l m hvA hvV → p.1 = none ∧ p.2 = none) ∧
      (VerifiedNodeWeak idxA l m hvA hvV →
        ∃ ad od r t cs,
          p.2 = some cs ∧
          BoundClaim idxA m ad od ∧
          ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
          (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
            CallsInROM (linkA.cert.compiled.traceROM rom) cs) ∧
          ((retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = true ∧
            Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
            ((SampleBound 64 cs ∧
              ∃ step : NodeStep s kb tbl idxA m,
                p.1 = some step ∧ step.ad = ad ∧ step.od = od ∧
                step.r = r ∧ step.t = t ∧ step.cs = cs) ∨
             (¬ SampleBound 64 cs ∧ p.1 = none))) ∨
           (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∧
            p.1 = none))) := by
  classical
  by_cases hver : VerifiedNodeWeak idxA l m hvA hvV
  · obtain ⟨ad, od, r, t, cs, hclaim, hobs, hrom, hcont⟩ :=
      extract_fixed_weak P.decA hchkA hsA linkA P.code P.checks P.valid P.table P.kbSize hver
    by_cases hret : retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = true
    · have hexec := (hcont hret).1
      by_cases hsamp : SampleBound 64 cs
      · let step : NodeStep s kb tbl idxA m :=
          ⟨ad, od, r, t, cs, hclaim, Refine.Aggr.FixedRangeExecution.extract P.code hexec hsamp⟩
        exact ⟨(some step, some cs), fun _ => hver, fun h => (h hver).elim, fun _ =>
          ⟨ad, od, r, t, cs, rfl, hclaim, hobs, hrom,
            .inl ⟨hret, hexec, .inl ⟨hsamp, step, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
      · exact ⟨(none, some cs), (fun h => by cases h), fun h => (h hver).elim, fun _ =>
          ⟨ad, od, r, t, cs, rfl, hclaim, hobs, hrom,
            .inl ⟨hret, hexec, .inr ⟨hsamp, rfl⟩⟩⟩⟩
    · exact ⟨(none, some cs), (fun h => by cases h), fun h => (h hver).elim, fun _ =>
        ⟨ad, od, r, t, cs, rfl, hclaim, hobs, hrom,
          .inr ⟨Bool.eq_false_iff.mpr hret, rfl⟩⟩⟩
  · exact ⟨(none, none), (fun h => by cases h), fun _ => ⟨rfl, rfl⟩, fun h => (hver h).elim⟩

/-- Named log-indexed fixed-key selector under the weak pinned verifier. Extracts the
`NodeStep`, trace `cs`, and recovered child `ByteNode` list of every `VerifiedNodeWeak`
directly from the node itself, with no external child list. -/
noncomputable def fixedWeakSelector {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA) :
    FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA :=
  let pick (l : Log ByteAns) (m : ByteNode) :=
    Classical.choose (exists_fixedWeakEntry hvA hvV P hchkA hsA linkA l m)
  let hpick (l : Log ByteAns) (m : ByteNode) :=
    Classical.choose_spec (exists_fixedWeakEntry hvA hvV P hchkA hsA linkA l m)
  let read (l : Log ByteAns) (m : ByteNode) := (pick l m).1
  let traceOf (l : Log ByteAns) (m : ByteNode) := (pick l m).2
  let children (l : Log ByteAns) (m : ByteNode) :=
    match read l m with | some step => childrenOfStep step | none => []
  have hspec : FixedWeakSelectorSpec (vkA := vkA) (idxV := idxV) (blob := blob)
      hvA hvV linkA children read traceOf :=
    { children_eq := fun _ _ => rfl
      read_sound := fun l m => (hpick l m).1
      unverified_none := fun l m h =>
        let ⟨h1, h2⟩ := (hpick l m).2.1 h
        ⟨h1, h2, by
          have h1' : read l m = none := h1
          dsimp only [children]; rw [h1']⟩
      verified_spec := fun l m h => by
        obtain ⟨ad, od, r, t, cs, htr, hclaim, hobs, hrom, hcase⟩ := (hpick l m).2.2 h
        refine ⟨ad, od, r, t, cs, htr, hclaim, hobs, hrom, ?_⟩
        rcases hcase with ⟨hret, hexec, ⟨hsamp, step, hsome, had, hod, hr, ht, hcs⟩ | ⟨hns, hnone⟩⟩ |
          ⟨hrf, hnone⟩
        · have hsome' : read l m = some step := hsome
          refine .inl ⟨hret, hexec, .inl ⟨hsamp, step, hsome', had, hod, hr, ht, hcs, ?_⟩⟩
          have hch : children l m = childrenOfStep step := by dsimp only [children]; rw [hsome']
          rw [hch]
          have hsp := childrenOfStep_spec step
          rwa [had, hod, hr, ht, hcs] at hsp
        · have hnone' : read l m = none := hnone
          exact .inl ⟨hret, hexec, .inr ⟨hns, hnone', by dsimp only [children]; rw [hnone']⟩⟩
        · have hnone' : read l m = none := hnone
          exact .inr ⟨hrf, hnone', by dsimp only [children]; rw [hnone']⟩
      children_le_two := fun l m => by
        dsimp only [children]
        cases read l m with
        | none => simp
        | some step => exact childrenOfStep_length_le_two step
      children_of_not_aggr := fun l m hna => by
        have hnv : ¬ VerifiedNodeWeak idxA l m hvA hvV := fun hv => hna hv.aggr
        have h1' : read l m = none := ((hpick l m).2.1 hnv).1
        dsimp only [children]; rw [h1']
      extract_tree_spec := by intro _ _ _ _ hcl; exact extract_tree P hcl }
  ⟨(children, read, traceOf), hspec⟩

/-- **`AcceptedSound` for entry-gated fixed-key aggregation under the weak pinned verifier.**
Uses the named selector `sel := fixedWeakSelector hvA hvV P hchkA hsA linkA`, with no
`ChildKnowledgeAfter` hypothesis and no external child list. -/
theorem acceptedSound_fixed_weak {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) := by
  intro sel R
  refine ⟨fun l n hAcc hG _ => ?_, fun l n hAcc hG hnV => ?_⟩
  · have hAccW := (accepts_recSystem_gate.mp hAcc).1
    exact vmChildStatementWithCap_max_of_accepted_good_weak P.decV hchkV hsV hAccW hG
  · have hAccW := (accepts_recSystem_gate.mp hAcc).1
    have hA := isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode hAccW hnV
    have hver := verifiedNodeWeak_of_entry_accepted hA hAcc hG
    obtain ⟨ad, od, r, t, cs, _, hclaim, hobs, hrom, hcase⟩ := sel.verified_spec l n hver
    refine ⟨hA, ad, od, r, t, cs, hclaim, hobs, hrom, sel.children_le_two l n, ?_⟩
    rcases hcase with ⟨hret, hexec, ⟨hsamp, _, _, _, _, _, _, _, hch⟩ | ⟨hns, _, hnil⟩⟩ |
      ⟨hrf, _, hnil⟩
    · exact .inl ⟨hret, hexec, .inl ⟨hsamp, hch⟩⟩
    · exact .inl ⟨hret, hexec, .inr ⟨hns, hnil⟩⟩
    · exact .inr ⟨hrf, hnil⟩

/-- **`AcceptedSound` for entry-gated fixed-key aggregation (weak verifier, static retention
discharged).** -/
theorem acceptedSound_fixed_weak_retained {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hret : retainedOkB Refine.retainedNames linkA.cert = true)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessedRetained s kb tbl kA kV idxA) := by
  intro sel R
  have hbase := acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls
  exact ⟨hbase.leaf, fun l n hAcc hG hnV =>
    fixedInnerWitnessed_to_retained hret (hbase.inner l n hAcc hG hnV)⟩

/-- **`AcceptedSound` for the sampled-good entry-gated weak system** (no retention or
sampling failure disjunct in `Witnessed`): strengthens `R.Good` by requiring
`SampleBound 64` on the selected trace `sel.traceOf l n`. -/
theorem acceptedSound_fixed_weak_strict {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hret : retainedOkB Refine.retainedNames linkA.cert = true)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let base := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    let R : RecSystem ByteAns ByteNode :=
      { base with Good := fun l n => base.Good l n ∧ ∀ cs, sel.traceOf l n = some cs → SampleBound 64 cs }
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessedStrict s kb tbl kA kV idxA) := by
  intro sel base R
  have hbase := acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls
  refine ⟨fun l n hAcc hG hV => hbase.leaf l n hAcc hG.1 hV, fun l n hAcc hG hnV => ?_⟩
  have hAccW := (accepts_recSystem_gate.mp hAcc).1
  have hA := isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode hAccW hnV
  have hver := verifiedNodeWeak_of_entry_accepted hA hAcc hG.1
  obtain ⟨ad, od, r, t, cs, htr, hclaim, hobs, _, hcase⟩ := sel.verified_spec l n hver
  have hrt := retainedOkB_frequent_of_all hret cs
  have hsamp : SampleBound 64 cs := hG.2 cs htr
  rcases hcase with ⟨_, hexec, ⟨_, _, _, _, _, _, _, _, hch⟩ | ⟨hns, _, _⟩⟩ | ⟨hrf, _, _⟩
  · exact ⟨hA, ad, od, r, t, cs, hclaim, hobs, hexec, hsamp, hch⟩
  · exact (hns hsamp).elim
  · rw [hrt] at hrf; cases hrf

/-- Corollary targeting `RecursionPcdIx.VmChildStatement` directly (via
`vmChildStatement_of_withCap`). -/
theorem acceptedSound_fixed_weak_vmChildStatement {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) := by
  intro sel R
  have h := acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls
  exact ⟨fun l n hAcc hG hV => vmChildStatement_of_withCap (h.leaf l n hAcc hG hV), h.inner⟩

/-- Corollary targeting `CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)`. -/
theorem acceptedSound_fixed_weak_compiledCap {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV)
      (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) := by
  intro sel R
  have h := acceptedSound_fixed_weak_vmChildStatement hvA hvV P hchkA hsA linkA hchkV hsV calls
  refine ⟨fun l n hAcc hG hV => ?_, h.inner⟩
  exact (Refine.EndToEnd.CompiledIxVMAggrE2E.vmChildStatementWithCap_2_39_iff
    kA kV sysV TV idxV n).mpr (h.leaf l n hAcc hG hV)

/-! ## `AggregateExecutionRelFor` / `AggrWitnessedRelFor` adapters -/

/-- `MultiStarkAggrPcd.AggregateExecutionRelFor` instantiated on the entry-gated weak
fixed-key system with the self-contained selector `fixedWeakSelector`. -/
theorem aggregateExecutionRelFor_fixed_weak {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AggregateExecutionRelFor preparedA (IsAggrNode kA kV) R claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) := by
  intro sel R
  refine ⟨fun l n hna => sel.children_of_not_aggr l n hna, fun l n hA hAcc hG => ?_⟩
  have hver := verifiedNodeWeak_of_entry_accepted hA hAcc hG
  obtain ⟨ad, od, r, t, cs, _, hclaim, hobs, hrom, hcase⟩ := sel.verified_spec l n hver
  obtain ⟨entry, hfe, hname⟩ := hfind
  have hpobs : preparedA.ObsFn ixAggrEntry (claimArgsOf n.2.1) r t cs := by
    refine ⟨entry, hfe, ?_⟩
    rw [claimArgsOf_of_boundClaim hclaim, hname, hsrc]
    exact hobs
  refine ⟨r, t, cs, hpobs, hrom, sel.children_le_two l n, ?_⟩
  rcases hcase with ⟨hret, hexec, ⟨hsamp, _, _, _, _, _, _, _, hch⟩ | ⟨hns, _, hnil⟩⟩ |
    ⟨hrf, _, hnil⟩
  · exact .inl ⟨hret, hsamp, ad, od, r, t, hobs, hexec, hch⟩
  · exact .inr ⟨.inr hns, hnil⟩
  · exact .inr ⟨.inl hrf, hnil⟩

/-- `AcceptedSound` with `MultiStarkAggrPcd.AggrWitnessedRelFor` on the entry-gated weak
fixed-key system. -/
theorem acceptedSound_aggrWitnessedRelFor_fixed_weak {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (AggrWitnessedRelFor preparedA claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV) := by
  intro sel R
  have hleaf := (acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls).leaf
  have hagg := aggregateExecutionRelFor_fixed_weak preparedA hsrc hfind hvA hvV P hchkA hsA linkA
    calls
  refine ⟨hleaf, fun l n hAcc hG hnV => ?_⟩
  have hA := isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode
    (accepts_recSystem_gate.mp hAcc).1 hnV
  obtain ⟨r, t, cs, hobs, hch⟩ := hagg.execution l n hA hAcc hG
  exact .inl ⟨hA, r, t, cs, hobs, hch⟩

/-- Retained variant of `aggregateExecutionRelFor_fixed_weak`. -/
theorem aggregateExecutionRelFor_fixed_weak_retained {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hret : retainedOkB Refine.retainedNames linkA.cert = true)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AggregateExecutionRelFor preparedA (IsAggrNode kA kV) R claimArgsOf
      (FixedExecChildrenRetained s kb tbl) := by
  intro sel R
  refine ⟨fun l n hna => sel.children_of_not_aggr l n hna, fun l n hA hAcc hG => ?_⟩
  have hver := verifiedNodeWeak_of_entry_accepted hA hAcc hG
  obtain ⟨ad, od, r, t, cs, _, hclaim, hobs, _, hcase⟩ := sel.verified_spec l n hver
  obtain ⟨entry, hfe, hname⟩ := hfind
  have hpobs : preparedA.ObsFn ixAggrEntry (claimArgsOf n.2.1) r t cs := by
    refine ⟨entry, hfe, ?_⟩
    rw [claimArgsOf_of_boundClaim hclaim, hname, hsrc]
    exact hobs
  have hrt := retainedOkB_frequent_of_all hret cs
  rcases hcase with ⟨_, hexec, ⟨hsamp, _, _, _, _, _, _, _, hch⟩ | ⟨hns, _, hnil⟩⟩ | ⟨hrf, _, _⟩
  · exact ⟨r, t, cs, hpobs, ⟨ad, od, r, t, hexec⟩, sel.children_le_two l n,
      .inl ⟨hsamp, ad, od, r, t, hobs, hexec, hch⟩⟩
  · exact ⟨r, t, cs, hpobs, ⟨ad, od, r, t, hexec⟩, sel.children_le_two l n,
      .inr ⟨hns, hnil⟩⟩
  · rw [hrt] at hrf; cases hrf

/-- Retained variant of `acceptedSound_aggrWitnessedRelFor_fixed_weak`. -/
theorem acceptedSound_aggrWitnessedRelFor_fixed_weak_retained {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hret : retainedOkB Refine.retainedNames linkA.cert = true)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (AggrWitnessedRelFor preparedA claimArgsOf (FixedExecChildrenRetained s kb tbl) kA kV) := by
  intro sel R
  have hleaf := (acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls).leaf
  have hagg := aggregateExecutionRelFor_fixed_weak_retained preparedA hsrc hfind hvA hvV P
    hchkA hsA linkA hret calls
  refine ⟨hleaf, fun l n hAcc hG hnV => ?_⟩
  have hA := isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode
    (accepts_recSystem_gate.mp hAcc).1 hnV
  obtain ⟨r, t, cs, hobs, hch⟩ := hagg.execution l n hA hAcc hG
  exact .inl ⟨hA, r, t, cs, hobs, hch⟩

/-- Because `AcceptedSound` is proved unconditionally on the entry-gated weak fixed-key
system, `ChildKnowledgeAfter` follows directly from `ChildExtractionAfter` alone (with
the exact same errors `κ`), and is equivalent to it for every non-empty adversary class. -/
theorem childKnowledge_of_extraction_fixed_weak {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {K : Type} {setup : OracleComp ByteAns K}
    {Class : AdversaryClass ByteAns K ByteNode} {κ : ℕ → ℕ → ℝ} :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV sel.children calls).gate (aggrEntryGate kA kV idxA)
    ChildExtractionAfter setup R Class (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) κ →
    ChildKnowledgeAfter setup R Class (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) κ :=
  fun hE => childKnowledge_of_extraction hE
    (acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV calls)

/-! ## Strong-verifier twin via `observations_of_deployed_fixed` -/

/-- Strong-verifier counterpart of `acceptedSound_fixed_weak`, constructed directly from
`CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` on `twoKeyEntryRecSystem`. -/
theorem acceptedSound_fixed_strong_of_observations {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    ∃ (children : Log ByteAns → ByteNode → List ByteNode)
      (read : Log ByteAns → StepMap s kb tbl idxA)
      (traceOf : Log ByteAns → ByteNode → Option (List (Call Fp))),
      (∀ l m, (children l m).length ≤ 2) ∧
      (∀ l m, ¬ IsAggrNode kA kV m → children l m = []) ∧
      (∀ l m, children l m = match read l m with | some step => childrenOfStep step | none => []) ∧
      (∀ l m, (read l m).isSome = true → VerifiedNode idxA l m hvA hvV) ∧
      (∀ l m, VerifiedNode idxA l m hvA hvV →
        ∃ cs, traceOf l m = some cs ∧
          ((∃ step, read l m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns,
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        AcceptedSound R (IsVmNode kA kV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
          (FixedStepWitnessed s kb tbl linkA.cert kA kV idxA)) := by
  classical
  let obs (l : Log ByteAns) :=
    Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed
      hvA hvV P hchkA hsA linkA l
  let read (l : Log ByteAns) := Classical.choose (obs l)
  let traceOf (l : Log ByteAns) := Classical.choose (Classical.choose_spec (obs l))
  have hobs (l : Log ByteAns) := Classical.choose_spec (Classical.choose_spec (obs l))
  let children (l : Log ByteAns) (m : ByteNode) :=
    match read l m with | some step => childrenOfStep step | none => []
  have hle : ∀ l m, (children l m).length ≤ 2 := fun l m => by
    dsimp only [children]
    cases read l m with
    | none => simp
    | some step => exact childrenOfStep_length_le_two step
  have hna : ∀ l m, ¬ IsAggrNode kA kV m → children l m = [] := fun l m h => by
    dsimp only [children]
    cases hr : read l m with
    | none => rfl
    | some step => exact (h ((hobs l).1 m (by change (read l m).isSome = true; rw [hr]; rfl)).aggr).elim
  refine ⟨children, read, traceOf, hle, hna, fun _ _ => rfl,
    fun l => (hobs l).1, fun l => (hobs l).2.1, fun calls => ?_⟩
  refine ⟨fun l n hAcc hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
    (vmChildStatement_of_accepted_good P.decV hchkV hsV
      (accepts_twoKeyEntry_iff.mp hAcc).1 hG hV d hcl),
    fun l n hAcc hG hnV => ?_⟩
  have hA := isAggrNode_of_accepts_of_not_isVmNode (accepts_twoKeyEntry_iff.mp hAcc).1 hnV
  have hver := verifiedNode_of_entry_accepted hA hAcc hG
  obtain ⟨cs, _, hcase⟩ := (hobs l).2.1 n hver
  refine ⟨hA, hle l n, ?_⟩
  rcases hcase with ⟨step, hsome, _⟩ | hbad
  · exact .inl ⟨step, by
      change FixedObservedChildren s kb tbl step.ad step.od step.r step.t step.cs (children l n)
      change read l n = some step at hsome
      dsimp only [children]
      rw [hsome]
      exact childrenOfStep_spec step⟩
  · cases hr : read l n with
    | some step => exact .inl ⟨step, by
        change FixedObservedChildren s kb tbl step.ad step.od step.r step.t step.cs (children l n)
        simpa only [children, hr] using childrenOfStep_spec step⟩
    | none => exact .inr ⟨⟨cs, hbad⟩, by
        change children l n = []
        simp only [children, hr]⟩

/-- Full `FixedInnerWitnessed` `AcceptedSound` on the strong entry-gated system
`twoKeyEntryRecSystem`, reusing `FixedVerifiedNode.extract`. -/
theorem acceptedSound_fixed_strong {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    ∃ (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l m, (children l m).length ≤ 2) ∧
      (∀ l m, ¬ IsAggrNode kA kV m → children l m = []) ∧
      (∀ calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns,
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        AcceptedSound R (IsVmNode kA kV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
          (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA)) := by
  classical
  have pick (l : Log ByteAns) (m : ByteNode) :
      ∃ cs : List ByteNode, cs.length ≤ 2 ∧ (¬ IsAggrNode kA kV m → cs = []) ∧
        (VerifiedNode idxA l m hvA hvV → FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA m cs) := by
    by_cases hver : VerifiedNode idxA l m hvA hvV
    · obtain ⟨ad, od, r, t, tr, hclaim, hobs, hrom, hcont⟩ :=
        Refine.Aggr.FixedVerifiedNode.extract P.decA hchkA hsA linkA P.code P.checks P.valid
          P.table P.kbSize hver
      by_cases hret : retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent tr) linkA.cert = true
      · have hexec := (hcont hret).1
        by_cases hsamp : SampleBound 64 tr
        · let obs := Refine.Aggr.FixedRangeExecution.extract P.code hexec hsamp
          have hsp := childrenOfObserved_spec obs
          have hle := fixedObservedChildren_length_le_two hsp
          exact ⟨childrenOfObserved obs, hle, fun h => (h hver.aggr).elim, fun _ =>
            ⟨hver.aggr, ad, od, r, t, tr, hclaim, hobs, hrom, hle,
              .inl ⟨hret, hexec, .inl ⟨hsamp, hsp⟩⟩⟩⟩
        · exact ⟨[], by simp, fun _ => rfl, fun _ =>
            ⟨hver.aggr, ad, od, r, t, tr, hclaim, hobs, hrom, by simp,
              .inl ⟨hret, hexec, .inr ⟨hsamp, rfl⟩⟩⟩⟩
      · exact ⟨[], by simp, fun _ => rfl, fun _ =>
          ⟨hver.aggr, ad, od, r, t, tr, hclaim, hobs, hrom, by simp,
            .inr ⟨Bool.eq_false_iff.mpr hret, rfl⟩⟩⟩
    · exact ⟨[], by simp, fun _ => rfl, fun h => (hver h).elim⟩
  let children (l : Log ByteAns) (m : ByteNode) := Classical.choose (pick l m)
  have hpick (l : Log ByteAns) (m : ByteNode) := Classical.choose_spec (pick l m)
  refine ⟨children, fun l m => (hpick l m).1, fun l m => (hpick l m).2.1, fun calls => ?_⟩
  refine ⟨fun l n hAcc hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
    (vmChildStatement_of_accepted_good P.decV hchkV hsV
      (accepts_twoKeyEntry_iff.mp hAcc).1 hG hV d hcl),
    fun l n hAcc hG hnV => ?_⟩
  have hA := isAggrNode_of_accepts_of_not_isVmNode (accepts_twoKeyEntry_iff.mp hAcc).1 hnV
  exact (hpick l n).2.2 (verifiedNode_of_entry_accepted hA hAcc hG)

/-! ## Negative controls and sanity checks -/

/-- Negative control: the entry-gated weak system rejects any aggregation node failing
`checkEntry idxA`. -/
theorem not_accepts_entryWeak_of_checkEntry_false {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n) (hno : checkEntry idxA n = false) :
    ¬ Accepts ((twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls).gate
      (aggrEntryGate kA kV idxA)).verifier l n := by
  intro hacc
  have hg := (aggrEntryGate_eq_true_iff.mp (accepts_recSystem_gate.mp hacc).2) ha
  rw [entryClaimOk_eq_checkEntry, hno] at hg
  cases hg

/-- Negative control: `ObservedSlots` rejects any shape index `≥ 19`. -/
theorem not_observedSlots_of_ge_19 {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ap : AllowedParams64} {ad od : Digest32Words}
    {calls : List (Call Fp)} {shape : Nat} {slots : List (Bool × Digest32Words)}
    (hge : 19 ≤ shape) :
    ¬ ObservedSlots s kb tbl ap ad od calls shape slots := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [Nat.add_comm]
  intro h
  exact h

/-- Negative control: `FixedObservedChildren` rejects any child list of length `> 2`. -/
theorem not_fixedObservedChildren_of_length_gt_two {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {ad od : Digest32Words} {r : SourceValue Fp}
    {t : Heap Fp} {cs : List (Call Fp)} {children : List ByteNode}
    (hgt : 2 < children.length) :
    ¬ FixedObservedChildren s kb tbl ad od r t cs children :=
  fun h => Nat.not_le_of_gt hgt (fixedObservedChildren_length_le_two h)

/-- Negative control: an IxVM leaf node cannot satisfy `FixedInnerWitnessed`. -/
theorem not_fixedInnerWitnessed_of_isVmNode {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    {kA kV : Key} {idxA : Nat} {n : ByteNode} {children : List ByteNode}
    (hV : IsVmNode kA kV n) :
    ¬ FixedInnerWitnessed s kb tbl certA kA kV idxA n children := by
  intro h
  cases h.1.symm.trans hV

/-- Negative control: empty claims bytes cannot satisfy `FixedInnerWitnessed`. -/
theorem not_fixedInnerWitnessed_of_empty_claims {s : Generic.Source Fp} {kb : ByteArray}
    {tbl : FlatIxvmTables} {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    {kA kV : Key} {idxA : Nat} {vk pb : ByteArray} {children : List ByteNode} :
    ¬ FixedInnerWitnessed s kb tbl certA kA kV idxA (vk, ByteArray.empty, pb) children := by
  rintro ⟨_, _, _, _, _, _, ⟨_, _, ⟨_, hd, _⟩, _, _⟩, _⟩
  have hnone : Wire.decodeClaims ByteArray.empty = none := rfl
  cases hnone.symm.trans hd

/-- Sanity check: `claimArgsOf` rejects empty claims bytes. -/
theorem claimArgsOf_empty : claimArgsOf ByteArray.empty = [] := rfl

/-! ## Axiom locks -/

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.claimArgsOf_of_boundClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimArgsOf_of_boundClaim

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.slotChildSpec_to_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slotChildSpec_to_gates

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.observedSlots_of_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observedSlots_of_observed

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.recover_children_of_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recover_children_of_observed

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.fixedObservedChildren_to_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedObservedChildren_to_gates

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_weak_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_weak_retained

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_weak_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_weak_strict

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_weak_vmChildStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_weak_vmChildStatement

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_weak_compiledCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_weak_compiledCap

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.aggregateExecutionRelFor_fixed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateExecutionRelFor_fixed_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_aggrWitnessedRelFor_fixed_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.aggregateExecutionRelFor_fixed_weak_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateExecutionRelFor_fixed_weak_retained

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_aggrWitnessedRelFor_fixed_weak_retained

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.childKnowledge_of_extraction_fixed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms childKnowledge_of_extraction_fixed_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_strong_of_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_strong_of_observations

/-- info: 'Refine.EndToEnd.AcceptedSoundFixed.acceptedSound_fixed_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_fixed_strong

end Refine.EndToEnd.AcceptedSoundFixed
