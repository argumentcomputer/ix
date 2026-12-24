import IxCCAiur.Compression.Refine.Aggr.FixedLoader
import IxCCAiur.Compression.Refine.Aggr.FixedVerifier
import IxCCAiur.Compression.Refine.Aggr.Slice
import IxCCAiur.Compression.Refine.Rep.Abs
import IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution

/-! # Recursive children in the fixed aggregation program

The recursive branch loads its own system before verifying its child.
The calls below have the same system value and intermediate heap. The
returned claim list determines the claim bytes' length. The proof bytes
are a canonical encoding of the batch the reader obtained from advice.
-/

set_option autoImplicit false

namespace Refine.Aggr.FixedRecursive

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RecursionEntryPure WireBridge
open MultiStark (F)
open Refine.Lenient Refine.StarkVerifier
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

variable {s : Source F} {dv sys key r : SourceValue F} {da : Digest32Words}
  {h mid h' : Heap F} {loadCalls childCalls : List (Call F)} {c : U64List}

/-- The caller supplies the single returned claim, not an accepted child
proof. The check on the prepared source transfers both calls to the
reference semantics without changing either trace. -/
theorem extract {fuel : Nat} (shared : FixedSource.check s = true) (canon : WordsCanon da)
    (load : ObsFn s.world "Aggregation::aggr_load_sys" [.field 1, dv, wordsV da]
      h sys mid loadCalls)
    (verify : ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls)
    (loads : FieldArgsBounded loadCalls callBound) (calls : FieldArgsBounded childCalls callBound)
    (sample : SampleBound fuel childCalls)
    (row : RepU64ListList h' (.cons c .nil) r) (width : u64ListLen c = 18) :
    Heap.Extends h h' ∧ ∃ kb cb : ByteArray,
      keyDigest kb.data.toList = da ∧ cb.size = 160 ∧
      (readClaims (ofBytes cb.data.toList)).val = .cons c .nil ∧
      ChildBatch fuel kb cb h' r := by
  obtain ⟨e₁, kb, _, ok, rep, pin⟩ := FixedLoader.load_sys_one
    (FixedSource.transfer shared (by decide +kernel) load) loads
  obtain ⟨e₂, child⟩ := verify_child_observedF (kb := kb)
    (FixedSource.transfer shared (by decide +kernel) verify) calls ok rep sample
  obtain ⟨cb, _, read, rest, represented, single⟩ := child.single
  have same := Option.some.inj ((absU64ListList_sound represented).symm.trans
    (absU64ListList_sound row))
  obtain ⟨size, batch⟩ := single c same width.le
  rw [width] at size
  refine ⟨e₁.trans e₂, kb, cb, proj8_wordsV (keyDigest_canon _) canon pin, size, ?_, batch⟩
  rw [Refine.SysDes.readClaims_of_lax read rest (by
    simpa only [Array.length_toList, ByteArray.size] using
      (show cb.size < 2 ^ 35 by omega))]
  exact same

/-- The observations suffice for the verifier with a sampler fuel chosen
from the length of this execution. -/
theorem extract_lenient (shared : FixedSource.check s = true) (canon : WordsCanon da)
    (load : ObsFn s.world "Aggregation::aggr_load_sys" [.field 1, dv, wordsV da]
      h sys mid loadCalls)
    (verify : ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls)
    (loads : FieldArgsBounded loadCalls callBound) (calls : FieldArgsBounded childCalls callBound)
    (row : RepU64ListList h' (.cons c .nil) r) (width : u64ListLen c = 18) :
    Heap.Extends h h' ∧ ∃ kb cb : ByteArray,
      keyDigest kb.data.toList = da ∧ cb.size = 160 ∧
      (readClaims (ofBytes cb.data.toList)).val = .cons c .nil ∧
      ChildBatch (childCalls.length + 1) kb cb h' r :=
  extract shared canon load verify loads calls (sampleBound_of_length _) row width

/-- At the strict sampler bound, derive the weak pinned verifier for
the reconstructed child under the key policy and buffer limits. -/
theorem extract_pinned (shared : FixedSource.check s = true) (canon : WordsCanon da)
    (load : ObsFn s.world "Aggregation::aggr_load_sys" [.field 1, dv, wordsV da]
      h sys mid loadCalls)
    (verify : ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls)
    (loads : FieldArgsBounded loadCalls callBound) (calls : FieldArgsBounded childCalls callBound)
    (sample : SampleBound 64 childCalls)
    (row : RepU64ListList h' (.cons c .nil) r) (width : u64ListLen c = 18) :
    ∃ kb cb pb : ByteArray, keyDigest kb.data.toList = da ∧ cb.size = 160 ∧
      (readClaims (ofBytes cb.data.toList)).ok = 1 ∧
      (readClaims (ofBytes cb.data.toList)).val = .cons c .nil ∧
      verifyBatchBytesCore 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList) = 1 ∧
      (checkChildKey kb 18 = true → kb.size < 2 ^ 40 → pb.size < 2 ^ 40 →
        verifyBatchBytesPinnedWeak kb cb pb = true) := by
  obtain ⟨_, kb, cb, pin, size, one, batch⟩ :=
    extract shared canon load verify loads calls sample row width
  obtain ⟨rok, _, _, pb, _, _, _, _, core⟩ := batch
  rw [verifyBatchBytesCoreF_64] at core
  refine ⟨kb, cb, pb, pin, size, rok, one, core, ?_⟩
  intro checks hkb hpb
  unfold checkChildKey at checks
  split at checks
  · contradiction
  rename_i k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at checks
  obtain ⟨⟨⟨⟨policy, seg⟩, weights⟩, bounds⟩, len⟩ := checks
  have mirror : aggrVerifyChildBytes 1 da da (CompressWrapSpec.ofUInt8List kb.data.toList)
      (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1 := by
    unfold keyDigest at pin
    simp only [← ofBytes_eq_ofUInt8List, aggrVerifyChildBytes, pin, ite_self, digestWordsEqNat_self]
    exact core
  refine verifyBatchBytesPinnedWeak_of_childAccepted_sizeLt
    ⟨1, mirror⟩ hkb hpb ?_ ?_ hk policy seg weights bounds len
  · rw [one]; rfl
  · rw [one]; exact width

open AggregatePure CompressWrapSpec
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExecution (ChildResult)
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open private fieldWords fieldWords_rel claimDigest claimDigest_spec
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

private theorem recursive_claim {idx : Nat} {kb cb pb : ByteArray} {ad : Digest32Words}
    (ok : (readClaims (ofBytes cb.data.toList)).ok = 1)
    (one : (readClaims (ofBytes cb.data.toList)).val = .cons c .nil)
    (width : u64ListLen c = 18) (channel : aggrClaimField c 0 = 1)
    (entry : aggrClaimField c 1 = idx) (allowed : aggrClaimDigest c 2 = ad) :
    BoundClaim idx (kb, cb, pb) ad (aggrClaimDigest c 10) := by
  obtain ⟨cs, hd, hr⟩ := readClaims_decodeClaims cb ok
  rw [one] at hr
  rcases cs with ⟨_ | ⟨row, _ | ⟨row', rs⟩⟩⟩
  · contradiction
  · refine ⟨claimDigest c 2, claimDigest c 10, ⟨row, hd, ?_⟩,
      (claimDigest_spec _ _).trans allowed, claimDigest_spec _ _⟩
    rw [fieldWords_rel hr.1, width, claimFpOf_digestPair]
    change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) ::
      (List.ofFn (claimDigest c 2) ++ List.ofFn (claimDigest c 10)) = _
    rw [channel, entry, Nat.cast_one]
  · exact False.elim hr.2

/-- Specialize the recursive slot to the controller's public fields.
The resulting bound claim names the very digest returned at offset ten.
The two buffer bounds concern the recovered bytes. -/
theorem result {ap : AllowedParams} {ad : Digest32Words}
    (shared : FixedSource.check s = true) (canon : WordsCanon ap.selfVkDigest)
    (load : ObsFn s.world "Aggregation::aggr_load_sys"
      [.field 1, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest] h sys mid loadCalls)
    (verify : ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls)
    (loads : FieldArgsBounded loadCalls callBound) (calls : FieldArgsBounded childCalls callBound)
    (sample : SampleBound 64 childCalls)
    (row : RepU64ListList h' (.cons c .nil) r) (width : u64ListLen c = 18)
    (channel : aggrClaimField c 0 = 1) (entry : aggrClaimField c 1 = ap.aggrIdx)
    (allowed : aggrClaimDigest c 2 = ad) :
    ∃ kb cb pb : ByteArray, keyDigest kb.data.toList = ap.selfVkDigest ∧ cb.size = 160 ∧
      BoundClaim ap.aggrIdx (kb, cb, pb) ad (aggrClaimDigest c 10) ∧
      aggrVerifyChildBytes 1 ap.ixvmVkDigest ap.selfVkDigest
        (ofUInt8List kb.data.toList) (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1 ∧
      (kb.size < 2 ^ 40 → pb.size < 2 ^ 40 → ChildResult ap ad (kb, cb, pb)) := by
  obtain ⟨kb, cb, pb, pin, size, ok, one, core, weak⟩ :=
    extract_pinned shared canon load verify loads calls sample row width
  have hc := recursive_claim (kb := kb) (pb := pb) ok one width channel entry allowed
  have mirror : aggrVerifyChildBytes 1 ap.ixvmVkDigest ap.selfVkDigest
      (ofUInt8List kb.data.toList) (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1 := by
    unfold keyDigest at pin
    simp only [← ofBytes_eq_ofUInt8List, aggrVerifyChildBytes, pin]
    rw [show (if (1 : Nat) == 0 then ap.ixvmVkDigest else ap.selfVkDigest) = ap.selfVkDigest
      from rfl, digestWordsEqNat_self]
    exact core
  exact ⟨kb, cb, pb, pin, size, hc, mirror,
    fun hk hp => ⟨1, _, .inr ⟨rfl, hc⟩, mirror, fun check => weak check hk hp⟩⟩

/-- info: 'Refine.Aggr.FixedRecursive.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

/-- info: 'Refine.Aggr.FixedRecursive.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract
/-- info: 'Refine.Aggr.FixedRecursive.extract_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_lenient
/-- info: 'Refine.Aggr.FixedRecursive.extract_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_pinned

end Refine.Aggr.FixedRecursive
