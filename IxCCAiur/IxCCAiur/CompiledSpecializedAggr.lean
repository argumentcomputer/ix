import IxCCAiur.CompiledSourceLink
import IxCCAiur.Compression.AggrRangeEntry
import IxCCAiur.Compression.AggrWrapEntry
import IxCCAiur.Compression.AggrPairEntry

/-! # Source-to-Lean links for specialized aggregation entries

Connects checked `IxCC.Src` source-program runs to the specialized aggregation Lean roots:
- `AggrStreamEntry.verifyRangeLeaf` (2 digests + 6 byte streams, shape `10`),
- `AggrWrapEntry.verifyWrapIxvm` / `verifyWrapAggregate` (2 digests + 5 byte streams, shapes `0..1`),
- `AggrPairEntry.verifyPairFlat` / `verifyPairFlat{Ixvm,Aggr}{Ixvm,Aggr}` (2 digests + 20 byte
  streams, shapes `2..5`),
- `AggrPairEntry.verifyPairTree` / `verifyPairTree{Ixvm,Aggr}{Ixvm,Aggr}` (2 digests + 18 byte
  streams, shapes `6..9`).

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
open IxVM.Refinement (digest8Value)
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

/-- `IxCC.Translate` root satisfaction predicate for `AggrPairEntry.verifyPairFlat` (shapes `2..5`). -/
def PairFlatRootSat (leftKind rightKind : Nat) (P : Src.Program) (cid : Src.CId)
    (ctors : SourceCtors) : Prop :=
  ∀ (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors ad, relDigest ctors od,
         relByteList ctors allowed, relByteList ctors hint,
         relByteList ctors key0, relByteList ctors claims0, relByteList ctors proof0,
         relByteList ctors key1, relByteList ctors claims1, relByteList ctors proof1,
         relByteList ctors pre0, relByteList ctors pre1, relByteList ctors output,
         relByteList ctors subjL, relByteList ctors subjR, relByteList ctors subjOut,
         relByteList ctors asmL, relByteList ctors asmR, relByteList ctors asmOut,
         relByteList ctors axL, relByteList ctors axR, relByteList ctors axOut]
        (RNat (AggrPairEntry.verifyPairFlat leftKind rightKind ad od
          allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
          subjL subjR subjOut asmL asmR asmOut axL axR axOut)))

/-- `IxCC.Translate` root satisfaction predicate for `AggrPairEntry.verifyPairTree` (shapes `6..9`). -/
def PairTreeRootSat (leftKind rightKind : Nat) (P : Src.Program) (cid : Src.CId)
    (ctors : SourceCtors) : Prop :=
  ∀ (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors ad, relDigest ctors od,
         relByteList ctors allowed, relByteList ctors hint,
         relByteList ctors key0, relByteList ctors claims0, relByteList ctors proof0,
         relByteList ctors key1, relByteList ctors claims1, relByteList ctors proof1,
         relByteList ctors pre0, relByteList ctors pre1, relByteList ctors output,
         relByteList ctors asmL, relByteList ctors asmR, relByteList ctors asmOut,
         relByteList ctors axL, relByteList ctors axR, relByteList ctors axOut,
         relByteList ctors pathsBytes]
        (RNat (AggrPairEntry.verifyPairTree leftKind rightKind ad od
          allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
          asmL asmR asmOut axL axR axOut pathsBytes)))

/-- Source-to-Lean bridge for `AggrStreamEntry.verifyRangeLeaf`. -/
theorem verifyRangeLeaf_eq_one_of_src_run {front : Recheck.FrontFir} {cid : Src.CId}
    {ctors : SourceCtors}
    (hsat : RangeLeafRootSat front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint vk output preamble shards : List UInt8}
    (ha : PublicWords (F := F) (digest8Value a) ns)
    (hb : PublicWords (F := F) (digest8Value b) nc)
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
    (ha : PublicWords (F := F) (digest8Value a) ns)
    (hb : PublicWords (F := F) (digest8Value b) nc)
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
    (ha : PublicWords (F := F) (digest8Value a) ns)
    (hb : PublicWords (F := F) (digest8Value b) nc)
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

/-- Source-to-Lean bridge for specialized flat canonical pair merges (`AggrPairEntry.verifyPairFlat`,
shapes `2..5`). -/
theorem verifyPairFlat_eq_one_of_src_run {leftKind rightKind : Nat}
    {front : Recheck.FrontFir} {cid : Src.CId} {ctors : SourceCtors}
    (hsat : PairFlatRootSat leftKind rightKind front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : List UInt8}
    (ha : PublicWords (F := F) (digest8Value a) ns)
    (hb : PublicWords (F := F) (digest8Value b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors allowed, srcBytes ctors hint,
        srcBytes ctors key0, srcBytes ctors claims0, srcBytes ctors proof0,
        srcBytes ctors key1, srcBytes ctors claims1, srcBytes ctors proof1,
        srcBytes ctors pre0, srcBytes ctors pre1, srcBytes ctors output,
        srcBytes ctors subjL, srcBytes ctors subjR, srcBytes ctors subjOut,
        srcBytes ctors asmL, srcBytes ctors asmR, srcBytes ctors asmOut,
        srcBytes ctors axL, srcBytes ctors axR, srcBytes ctors axOut]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    AggrPairEntry.verifyPairFlat leftKind rightKind (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
      (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
      (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
      (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
      (WireBridge.ofBytes subjL) (WireBridge.ofBytes subjR) (WireBridge.ofBytes subjOut)
      (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
      (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
    (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
    (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
    (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
    (WireBridge.ofBytes subjL) (WireBridge.ofBytes subjR) (WireBridge.ofBytes subjOut)
    (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
    (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes allowed), relByteList ctors (WireBridge.ofBytes hint),
       relByteList ctors (WireBridge.ofBytes key0), relByteList ctors (WireBridge.ofBytes claims0),
       relByteList ctors (WireBridge.ofBytes proof0),
       relByteList ctors (WireBridge.ofBytes key1), relByteList ctors (WireBridge.ofBytes claims1),
       relByteList ctors (WireBridge.ofBytes proof1),
       relByteList ctors (WireBridge.ofBytes pre0), relByteList ctors (WireBridge.ofBytes pre1),
       relByteList ctors (WireBridge.ofBytes output),
       relByteList ctors (WireBridge.ofBytes subjL), relByteList ctors (WireBridge.ofBytes subjR),
       relByteList ctors (WireBridge.ofBytes subjOut),
       relByteList ctors (WireBridge.ofBytes asmL), relByteList ctors (WireBridge.ofBytes asmR),
       relByteList ctors (WireBridge.ofBytes asmOut),
       relByteList ctors (WireBridge.ofBytes axL), relByteList ctors (WireBridge.ofBytes axR),
       relByteList ctors (WireBridge.ofBytes axOut)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors allowed, srcBytes ctors hint,
       srcBytes ctors key0, srcBytes ctors claims0, srcBytes ctors proof0,
       srcBytes ctors key1, srcBytes ctors claims1, srcBytes ctors proof1,
       srcBytes ctors pre0, srcBytes ctors pre1, srcBytes ctors output,
       srcBytes ctors subjL, srcBytes ctors subjR, srcBytes ctors subjOut,
       srcBytes ctors asmL, srcBytes ctors asmR, srcBytes ctors asmOut,
       srcBytes ctors axL, srcBytes ctors axR, srcBytes ctors axOut] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    all_goals simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (AggrPairEntry.verifyPairFlat leftKind rightKind
        (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
        (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
        (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
        (WireBridge.ofBytes subjL) (WireBridge.ofBytes subjR) (WireBridge.ofBytes subjOut)
        (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
        (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut))) =
      some (.nat (AggrPairEntry.verifyPairFlat leftKind rightKind
        (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
        (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
        (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
        (WireBridge.ofBytes subjL) (WireBridge.ofBytes subjR) (WireBridge.ofBytes subjOut)
        (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
        (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

/-- Source-to-Lean bridge for specialized structural Merkle pair merges
(`AggrPairEntry.verifyPairTree`, shapes `6..9`). -/
theorem verifyPairTree_eq_one_of_src_run {leftKind rightKind : Nat}
    {front : Recheck.FrontFir} {cid : Src.CId} {ctors : SourceCtors}
    (hsat : PairTreeRootSat leftKind rightKind front.src cid ctors)
    {a b : Digest8} {ns nc : List Nat}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : List UInt8}
    (ha : PublicWords (F := F) (digest8Value a) ns)
    (hb : PublicWords (F := F) (digest8Value b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors allowed, srcBytes ctors hint,
        srcBytes ctors key0, srcBytes ctors claims0, srcBytes ctors proof0,
        srcBytes ctors key1, srcBytes ctors claims1, srcBytes ctors proof1,
        srcBytes ctors pre0, srcBytes ctors pre1, srcBytes ctors output,
        srcBytes ctors asmL, srcBytes ctors asmR, srcBytes ctors asmOut,
        srcBytes ctors axL, srcBytes ctors axR, srcBytes ctors axOut,
        srcBytes ctors pathsBytes]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    AggrPairEntry.verifyPairTree leftKind rightKind (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
      (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
      (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
      (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
      (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
      (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut)
      (WireBridge.ofBytes pathsBytes) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
    (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
    (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
    (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
    (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
    (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut)
    (WireBridge.ofBytes pathsBytes)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes allowed), relByteList ctors (WireBridge.ofBytes hint),
       relByteList ctors (WireBridge.ofBytes key0), relByteList ctors (WireBridge.ofBytes claims0),
       relByteList ctors (WireBridge.ofBytes proof0),
       relByteList ctors (WireBridge.ofBytes key1), relByteList ctors (WireBridge.ofBytes claims1),
       relByteList ctors (WireBridge.ofBytes proof1),
       relByteList ctors (WireBridge.ofBytes pre0), relByteList ctors (WireBridge.ofBytes pre1),
       relByteList ctors (WireBridge.ofBytes output),
       relByteList ctors (WireBridge.ofBytes asmL), relByteList ctors (WireBridge.ofBytes asmR),
       relByteList ctors (WireBridge.ofBytes asmOut),
       relByteList ctors (WireBridge.ofBytes axL), relByteList ctors (WireBridge.ofBytes axR),
       relByteList ctors (WireBridge.ofBytes axOut),
       relByteList ctors (WireBridge.ofBytes pathsBytes)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors allowed, srcBytes ctors hint,
       srcBytes ctors key0, srcBytes ctors claims0, srcBytes ctors proof0,
       srcBytes ctors key1, srcBytes ctors claims1, srcBytes ctors proof1,
       srcBytes ctors pre0, srcBytes ctors pre1, srcBytes ctors output,
       srcBytes ctors asmL, srcBytes ctors asmR, srcBytes ctors asmOut,
       srcBytes ctors axL, srcBytes ctors axR, srcBytes ctors axOut,
       srcBytes ctors pathsBytes] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    all_goals simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (AggrPairEntry.verifyPairTree leftKind rightKind
        (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
        (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
        (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
        (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
        (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut)
        (WireBridge.ofBytes pathsBytes))) =
      some (.nat (AggrPairEntry.verifyPairTree leftKind rightKind
        (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes allowed) (WireBridge.ofBytes hint)
        (WireBridge.ofBytes key0) (WireBridge.ofBytes claims0) (WireBridge.ofBytes proof0)
        (WireBridge.ofBytes key1) (WireBridge.ofBytes claims1) (WireBridge.ofBytes proof1)
        (WireBridge.ofBytes pre0) (WireBridge.ofBytes pre1) (WireBridge.ofBytes output)
        (WireBridge.ofBytes asmL) (WireBridge.ofBytes asmR) (WireBridge.ofBytes asmOut)
        (WireBridge.ofBytes axL) (WireBridge.ofBytes axR) (WireBridge.ofBytes axOut)
        (WireBridge.ofBytes pathsBytes))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

section AxiomFences

/-- info: 'IxCC.AiurBackend.CompiledSpecializedAggr.verifyPairFlat_eq_one_of_src_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairFlat_eq_one_of_src_run

/-- info: 'IxCC.AiurBackend.CompiledSpecializedAggr.verifyPairTree_eq_one_of_src_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairTree_eq_one_of_src_run

end AxiomFences

end IxCC.AiurBackend.CompiledSpecializedAggr
