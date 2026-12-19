import IxCCAiur.Compression.Refine.Aggr.FixedDispatch

/-! # Observations of the fixed-key batch verifier

The two outer batch functions contain no populated key constants.
Compare their prepared definitions, and invert them in the actual
world, which retains the populated constants and tables.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedBatch

open Aiur.Generic
open MultiStark (F)
open Refine.Aggr.FixedDispatch (closureOf matchesFunction lookup_of_match)

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::verify_batch_at_fixed" FixedDispatch.Code.FixedIxvmKey.verify_batch_at_fixed &&
  matchesFunction s "FixedIxvmKey::verify_batch_fixed" FixedDispatch.Code.FixedIxvmKey.verify_batch_fixed

theorem lookups {s : Source F} (ok : check s = true) :
    s.program.sourceFunction? "FixedIxvmKey::verify_batch_at_fixed" =
      some (closureOf FixedDispatch.Code.FixedIxvmKey.verify_batch_at_fixed) ∧
    s.program.sourceFunction? "FixedIxvmKey::verify_batch_fixed" =
      some (closureOf FixedDispatch.Code.FixedIxvmKey.verify_batch_fixed) := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨lookup_of_match a, lookup_of_match b⟩

end Refine.Aggr.FixedBatch

namespace Refine.Aggr.FixedBatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure CompressWrapSpec WireBridge
open Refine.Lenient Refine.StarkVerifier
open Refine.SysDes (readClaimsLax)

variable {s : Source F} {dv r : SourceValue F} {cb : ByteArray}
  {h h' : Heap F} {cs : List (Call F)}

/-- The observed read determines the batch, the location of the verifier
call, and its input heap. The consumed length agrees in the field, so
this equality on its own does not rule out wrapping the cursor. -/
theorem entry (checked : check s = true) (shared : FixedSource.check s = true)
    (ob : FixedDispatch.BatchObs s dv cb r h h' cs) :
    ∃ (B : BatchProof) (bv found : SourceValue F) (m t : Heap F) (vc sc : List (Call F)),
      ProofDes.BatchProofOk 1 B ∧ RepBatch m B bv ∧
      ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc ∧
      FieldArgsBounded vc callBound ∧ vc ⊆ cs ∧
      ObsFn s.world "StarkVerifier::assert_same_claims" [found, r] t (.field 1) h' sc ∧
      Heap.Extends h m ∧ Heap.Extends m t ∧
      RepU64ListList t (readClaimsLax (ofBytes cb.data.toList)).val r ∧
      (∀ X, RepU64ListList t X found →
        h' = t ∧ assertSameClaims X (readClaimsLax (ofBytes cb.data.toList)).val = 1 ∧
        X = (readClaimsLax (ofBytes cb.data.toList)).val) ∧
      ∃ (a : Heap F) (i : F) (bs : List (Call F)),
        ObsFn s.world "FixedIxvmKey::verify_batch_at_fixed"
          [.field i, natV (ProofDes.szBatch 1 B), r] a (.field 1) h' bs ∧ bs ⊆ cs := by
  obtain ⟨_, _, a, i, n, _, _, bs, digest, ext, rows, batch, bound, sub, _⟩ := ob
  rcases FixedDispatch.Paths.«FixedIxvmKey::verify_batch_at_fixed».obs (lookups checked).1 batch with
    ⟨m, rc, bv, stop, _, found, t, vc, _, _, sc, read, add, pos, ver, same, rfl, _, rfl, calls⟩
  obtain ⟨e, B, _, ok, rep, ret⟩ := ProofDes.read_batch_shape_rep
    (pin := 1) (i := i) (by unfold Canon; decide)
    (FixedSource.transfer shared (by decide +kernel) read).erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ret
  obtain ⟨rfl, stopEq⟩ := ret
  have len : n = (ProofDes.szBatch 1 B : F) := by
    apply add_left_cancel (a := i)
    exact Value.field.inj ((IxVM.Refinement.Ingress.binop_add add).symm.trans
      (pos.symm.trans stopEq))
  have subV : vc ⊆ bs := fun x hx => by rw [calls]; simp [hx]
  have e' := ver.heap_extends
  have row := repU64ListList_mono (e.trans e') rows
  refine ⟨B, bv, found, m, t, vc, sc, ok, rep, ver, bound.mono subV, fun x hx => sub (subV hx),
    same, digest.heap_extends.trans (ext.trans e), e', row, ?_, a, i, bs, ?_, sub⟩
  · intro X hx
    obtain ⟨eq, yes, _⟩ := Refine.Mmcs.assert_same_claims_refines
      (FixedSource.transfer shared (by decide +kernel) same).erase hx row
    exact ⟨eq, yes, (assertSameClaims_eq_one_iff _ _).mp yes⟩
  · rw [len] at batch
    exact batch

/-- info: 'Refine.Aggr.FixedBatch.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry

/-- Both endpoints of the comparison already represent claims. The assertion
leaves the heap unchanged. The singleton returned to the controller
therefore fixes the rows used as inputs to this comparison. -/
theorem same_claims {B : BatchProof} {found : SourceValue F} {c : U64List}
    (shared : FixedSource.check s = true)
    (ob : ObsFn s.world "StarkVerifier::assert_same_claims" [found, r] h (.field 1) h' cs)
    (rows : RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r)
    (header : RepU64ListList h (batchClaims B.headers) found)
    (returned : RepU64ListList h' (.cons c .nil) r)
    (one : FixedChild.claims cb = .cons c .nil)
    (width : u64ListLen c = 10) :
    h' = h ∧ assertSameClaims (batchClaims B.headers) (FixedChild.claims cb) = 1 ∧
    batchClaims B.headers = .cons c .nil ∧ ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) := by
  obtain ⟨rfl, same, _⟩ := Refine.Mmcs.assert_same_claims_refines
    (FixedSource.transfer shared (by decide +kernel) ob).erase header rows
  have eq := Option.some.inj ((absU64ListList_sound rows).symm.trans
    (absU64ListList_sound returned))
  rw [eq] at same
  have single := (assertSameClaims_eq_one_iff _ _).mp same
  refine ⟨rfl, by rw [one]; exact same, single, ?_⟩
  rw [single]
  rw [ProofDes.u64ListLen_eq] at width
  simp [ClaimsTotalOk, U64ListList.toL, width]

/-- info: 'Refine.Aggr.FixedBatch.same_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_claims

end Refine.Aggr.FixedBatch

namespace Refine.Aggr.FixedBatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure Refine.StarkVerifier
open Refine.ProofDes (headersL proofsL countBound)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

/-- The two list lengths called by the fixed batch controller. -/
def lengthNames : List String :=
  [«Lists::length<ProofDeserialize::ShardHeader>», «Lists::length<ProofDeserialize::Proof>»]

def lengthCheck (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (lengthNames ++ reachable lengthNames)

private theorem transferLength {s : Source F} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : lengthCheck s = true) (mem : name ∈ lengthNames)
    (obs : ObsFn s.world name args h r h' cs) : ObsFn W name args h r h' cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) obs

/-- Fixed-key checks still to be related to the circuit tables. Their heaps
and call lists come from the same execution, in program order. -/
def Steps (s : Source F) (B : BatchProof) (h h' : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (hv mv pv nv z l f input acc total : SourceValue F)
    (m3 m4 m8 mu m10 m11 m12 m13 : Heap F)
    (bounds budget widths unseg challenges messages shards zero : List (Call F)),
    Refine.RepShardHeaderList h B.headers hv ∧ Refine.RepBatchMessageList h B.messages mv ∧
    Refine.RepProofList h B.proofs pv ∧ Refine.RepOpenedRound h B.pinned nv ∧
    ObsFn s.world "FixedIxvmKey::assert_batch_bounds_fixed" [hv] h (.field 1) m3 bounds ∧
    ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] m3 (.field 1) m4 budget ∧
    ObsFn s.world "FixedIxvmKey::assert_closure_widths_ok_fixed" [hv, mv] m4 (.field 1) m8 widths ∧
    ObsFn s.world "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed" [hv] m8 (.field 1) mu unseg ∧
    ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] mu
      (.tuple [z, l, f, input]) m10 challenges ∧
    ObsFn W "StarkVerifier::messages_acc" [.tuple [.field 0, .field 0, .field 0], mv, l, f]
      m10 acc m11 messages ∧
    ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, .field 0, input, z, l, f, acc]
      m11 total m12 shards ∧
    ObsFn W "StarkVerifier::ext_is_zero" [total] m12 (.field 1) m13 zero ∧
    Heap.Extends m13 h' ∧
    bounds ⊆ cs ∧ budget ⊆ cs ∧ widths ⊆ cs ∧ unseg ⊆ cs ∧
    challenges ⊆ cs ∧ messages ⊆ cs ∧ shards ⊆ cs ∧ zero ⊆ cs

/-- The controller reads a nonempty bounded list of headers with one proof
per header, checks the closure pairs and returns exactly the header claims. -/
theorem body {s : Source F} {B : BatchProof} {bv found : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checked : check s = true) (shared : FixedSource.check s = true)
    (lengths : lengthCheck s = true) (rep : Refine.RepBatch h B bv)
    (ok : ProofDes.BatchProofOk 1 B)
    (ob : ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs) :
    Heap.Extends h h' ∧ Refine.RepU64ListList h' (batchClaims B.headers) found ∧
    shardHeaderListLen B.headers ≠ 0 ∧ shardHeaderListLen B.headers ≤ 65536 ∧
    shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
    assertClosurePairs B.messages u64Zero u64Zero 0 = 1 ∧ Steps s B h h' cs := by
  obtain ⟨xH, xM, xP, xN, hval, hH, hM, hP, hN⟩ := rep
  rcases FixedDispatch.Paths.«FixedIxvmKey::verify_batch_fixed».obs (lookups checked).2 ob with
    ⟨hv, mv, pv, nv, vCnt, m2, csCnt, vLen, m1, csLen, vBnd, m3, csBnd, vBud, m4, csBud,
      vLP, vLH, m5, csLP, m6, csLH, vPr, m7, csPr, vW, m8, csW, vU, mu, csU,
      m10, csCh, z, l, f, input, acc, m11, csAcc, total, m12, csSh, vZ, m13, csZ, csCl,
      hbat, eLen, eCnt, _, eBnd, rfl, eBud, rfl, eLP, eLH, hLeq, ePr, _, eW, rfl, eU, rfl,
      eCh, eAcc, eSh, eZ, rfl, eCl, trace⟩
  rw [hval] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have headers := repHeaders_of_rep hH
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader headers
    (transferLength lengths (by decide +kernel) eLen)
  obtain ⟨rfl, _, ne, cap⟩ := FixedSource.count shared eCnt
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnB : (headersL B.headers).length < countBound := ok.1.1
  have hpB : (proofsL B.proofs).length < countBound := ok.2.2.1.1
  have hnp : (headersL B.headers).length < p := by omega
  rw [val_natCast hnp] at ne cap
  have ext4 := eBnd.heap_extends.trans eBud.heap_extends
  obtain ⟨rfl, rfl⟩ := lenProofs_leaf StarkVerifier.RepProof (repProofs_mono ext4 (repProofs_of_rep hP))
    (transferLength lengths (by decide +kernel) eLP)
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader (repHeaders_mono ext4 headers)
    (transferLength lengths (by decide +kernel) eLH)
  have eq : (proofsL B.proofs).length = (headersL B.headers).length :=
    natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  obtain ⟨rfl, _, pairs⟩ := FixedSource.pairs shared
    (repMessages_mono ext4 (repMessages_iff_rep.2 hM)) ePr
  have ext13 := (((((ext4.trans eW.heap_extends).trans eU.heap_extends).trans
    eCh.heap_extends).trans eAcc.heap_extends).trans eSh.heap_extends).trans eZ.heap_extends
  obtain ⟨ext, claims⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono ext13 headers) (FixedSource.transfer shared (by decide +kernel) eCl)
  rw [StarkVerifier.shardHeaderListLen_eq, StarkVerifier.shardProofListLen_eq]
  refine ⟨ext13.trans ext, claims, ne, cap, eq, pairs, ?_⟩
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hH, hM, hP, hN, eBnd, eBud, eW, eU, eCh,
    FixedSource.transfer shared (by decide +kernel) eAcc, eSh,
    FixedSource.transfer shared (by decide +kernel) eZ, ext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x hx
    rw [trace]
    simp [hx]

/-- info: 'Refine.Aggr.FixedBatch.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body

end Refine.Aggr.FixedBatch
