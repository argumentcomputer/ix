import IxCCAiur.CompiledSourceLink
import IxCCAiur.Compression.AggrRangeEntry
import IxCCAiur.Compression.AggrWrapEntry

/-! # Source-to-Lean links for specialized aggregation entries

Connects checked `IxCC.Src` source-program runs to the specialized aggregation Lean roots:
- `AggrStreamEntry.verifyRangeLeaf` (2 digests + 6 byte streams),
- `AggrWrapEntry.verifyWrapIxvm` (2 digests + 5 byte streams),
- `AggrWrapEntry.verifyWrapAggregate` (2 digests + 5 byte streams).

Each theorem uses `IxCC.Translate.run_ok_of_evC` and `IxCC.Translate.run_unique` to eliminate
the `.stuck` disjunct and equate the observed literal `1` with the Lean function's output on
the exact decoded `StarkWire.Digest32Words` and `WireBridge.ofBytes` arguments. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledSpecializedAggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Translate (EvC FunQ AllR RNat run_ok_of_evC run_unique)
open RecursiveFirInput (SourceCtors PublicWords srcDigest srcBytes)
open StarkWire (Digest32Words ByteList)
open Ix.Cert.IxVMBridge (Digest8)
open IxVM.Refinement (digestValue)
open CompiledSourceLink (F digest32OfDigest8 srcByteList_ofBytes relDigest relByteList
  publicWords_digestValue_eq)

/-- `IxCC.Translate` root satisfaction predicate for `AggrStreamEntry.verifyRangeLeaf`. -/
def RangeLeafRootSat (P : Src.Program) (cid : Src.CId) (ctors : SourceCtors) : Prop :=
  ∀ (ad cd : Digest32Words) (allowed hint vk output preamble shards : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors ad, relDigest ctors cd,
         relByteList ctors allowed, relByteList ctors hint,
         relByteList ctors vk, relByteList ctors output,
         relByteList ctors preamble, relByteList ctors shards]
        (RNat (AggrStreamEntry.verifyRangeLeaf ad cd allowed hint vk output preamble shards)))

/-- `IxCC.Translate` root satisfaction predicate for `AggrWrapEntry.verifyWrapIxvm`. -/
def WrapIxvmRootSat (P : Src.Program) (cid : Src.CId) (ctors : SourceCtors) : Prop :=
  ∀ (ad od : Digest32Words) (allowed hint key claims proof : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors ad, relDigest ctors od,
         relByteList ctors allowed, relByteList ctors hint,
         relByteList ctors key, relByteList ctors claims, relByteList ctors proof]
        (RNat (AggrWrapEntry.verifyWrapIxvm ad od allowed hint key claims proof)))

/-- `IxCC.Translate` root satisfaction predicate for `AggrWrapEntry.verifyWrapAggregate`. -/
def WrapAggregateRootSat (P : Src.Program) (cid : Src.CId) (ctors : SourceCtors) : Prop :=
  ∀ (ad od : Digest32Words) (allowed hint key claims proof : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors ad, relDigest ctors od,
         relByteList ctors allowed, relByteList ctors hint,
         relByteList ctors key, relByteList ctors claims, relByteList ctors proof]
        (RNat (AggrWrapEntry.verifyWrapAggregate ad od allowed hint key claims proof)))

/-- Source-to-Lean bridge for `AggrStreamEntry.verifyRangeLeaf`. -/
theorem verifyRangeLeaf_eq_one_of_src_run {front : Recheck.FrontFir} {cid : Src.CId}
    {ctors : SourceCtors}
    (hsat : RangeLeafRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint vk output preamble shards : List UInt8}
    (ha : PublicWords (F := F) (digestValue a) ns)
    (hb : PublicWords (F := F) (digestValue b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors vk,
        srcBytes ctors output, srcBytes ctors preamble, srcBytes ctors shards]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    AggrStreamEntry.verifyRangeLeaf (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes vk)
      (WireBridge.ofBytes output) (WireBridge.ofBytes preamble) (WireBridge.ofBytes shards) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes vk)
    (WireBridge.ofBytes output) (WireBridge.ofBytes preamble) (WireBridge.ofBytes shards)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes allowed), relByteList ctors (WireBridge.ofBytes hint),
       relByteList ctors (WireBridge.ofBytes vk), relByteList ctors (WireBridge.ofBytes output),
       relByteList ctors (WireBridge.ofBytes preamble), relByteList ctors (WireBridge.ofBytes shards)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors vk,
       srcBytes ctors output, srcBytes ctors preamble, srcBytes ctors shards] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (AggrStreamEntry.verifyRangeLeaf (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes vk) (WireBridge.ofBytes output) (WireBridge.ofBytes preamble)
        (WireBridge.ofBytes shards))) =
      some (.nat (AggrStreamEntry.verifyRangeLeaf (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes vk) (WireBridge.ofBytes output) (WireBridge.ofBytes preamble)
        (WireBridge.ofBytes shards))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

/-- Source-to-Lean bridge for `AggrWrapEntry.verifyWrapIxvm`. -/
theorem verifyWrapIxvm_eq_one_of_src_run {front : Recheck.FrontFir} {cid : Src.CId}
    {ctors : SourceCtors}
    (hsat : WrapIxvmRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key claims proof : List UInt8}
    (ha : PublicWords (F := F) (digestValue a) ns)
    (hb : PublicWords (F := F) (digestValue b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors key,
        srcBytes ctors claims, srcBytes ctors proof]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    AggrWrapEntry.verifyWrapIxvm (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes key)
      (WireBridge.ofBytes claims) (WireBridge.ofBytes proof) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes key)
    (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes allowed), relByteList ctors (WireBridge.ofBytes hint),
       relByteList ctors (WireBridge.ofBytes key), relByteList ctors (WireBridge.ofBytes claims),
       relByteList ctors (WireBridge.ofBytes proof)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors key,
       srcBytes ctors claims, srcBytes ctors proof] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (AggrWrapEntry.verifyWrapIxvm (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key) (WireBridge.ofBytes claims) (WireBridge.ofBytes proof))) =
      some (.nat (AggrWrapEntry.verifyWrapIxvm (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key) (WireBridge.ofBytes claims) (WireBridge.ofBytes proof))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

/-- Source-to-Lean bridge for `AggrWrapEntry.verifyWrapAggregate`. -/
theorem verifyWrapAggregate_eq_one_of_src_run {front : Recheck.FrontFir} {cid : Src.CId}
    {ctors : SourceCtors}
    (hsat : WrapAggregateRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key claims proof : List UInt8}
    (ha : PublicWords (F := F) (digestValue a) ns)
    (hb : PublicWords (F := F) (digestValue b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors key,
        srcBytes ctors claims, srcBytes ctors proof]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    AggrWrapEntry.verifyWrapAggregate (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes key)
      (WireBridge.ofBytes claims) (WireBridge.ofBytes proof) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint) (WireBridge.ofBytes key)
    (WireBridge.ofBytes claims) (WireBridge.ofBytes proof)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes allowed), relByteList ctors (WireBridge.ofBytes hint),
       relByteList ctors (WireBridge.ofBytes key), relByteList ctors (WireBridge.ofBytes claims),
       relByteList ctors (WireBridge.ofBytes proof)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors allowed, srcBytes ctors hint, srcBytes ctors key,
       srcBytes ctors claims, srcBytes ctors proof] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (AggrWrapEntry.verifyWrapAggregate (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key) (WireBridge.ofBytes claims) (WireBridge.ofBytes proof))) =
      some (.nat (AggrWrapEntry.verifyWrapAggregate (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key) (WireBridge.ofBytes claims) (WireBridge.ofBytes proof))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

end IxCC.AiurBackend.CompiledSpecializedAggr
