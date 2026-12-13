import IxCCAiur.HopEntrySound
import IxCCAiur.Compression.WireBridge.Multi.HopFinal124
import IxCCAiur.Compression.WireBridge.StrictEntry
import Ix.Cert.MultiStark.FixedTables

/-! # A compiled canonical fixed-hop entry and its child at 124 bits

The compiled fixed-hop entry `FixedHop::verify_root` of a certified build, rooted at
`RecursionEntryCanon.verifyFixedHopWithCanon pinned`, verifies a child hop proof in-circuit.

* `fixedHopCanon_child124`: every unit-returning call of the entry on public digests `(a, b)`,
  in the world the certified gate link evaluates in, carries child bytes `(vkC, cb, pb)` with
  `vkC` the pinned child key, such that the pinned fixed-hop verifier accepts them on `(a, b)`,
  the schedule, shape and quotient-domain checks hold, CertiFRI's strong pinned verifier
  `P.verifyBytesPinned` accepts the child proof, and the child key carries CertiFRI's 124-bit
  Johnson-regime soundness statement (`HopSound124Imported`).
* `OuterEntryBound`, `fixedHopCanon_outer_bound`: when the outer proof system bounds, for every
  property consumed from unit-returning entry calls, the probability `fail post` that it accepts
  a proof claiming `(a, b)` with `¬ post a b` by `ε`, the same `ε` bounds the failure of
  `ChildHop124`.

The statements are about the certified gate link and the source root; they do not depend on
which compression-intrinsic bindings the build activates.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.HopFixedHopFinal

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire (Digest32Words ByteList packDigest blake3HashBytes)
open Ix.Cert.IxVMBridge (Digest8)
open IxVM.Refinement (digestValue)
open CompiledSourceLink (digest32OfDigest8)
open CertifiedPassChain (CertifiedEntryLinked recursiveAbi)
open HopEntrySound (RootSatOf rootDeclaredArityOk entry_eval_sound_of_rootSat_checked)
open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.Exec.Stark
open CertiFri.Oracle CertiFri.Exec Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned
  ByteLinkPinnedFixed GoldilocksExt3 VerifyBytesPinnedKeyed VerifyBytesPinnedMultiKeyed
  VerifyBytesPinnedImported

theorem canonicalBytes_ofBytes :
    ∀ bs : List UInt8, VerifierEntries.canonicalBytes (WireBridge.ofBytes bs)
  | [] => trivial
  | b :: bs => ⟨b.toNat_lt, canonicalBytes_ofBytes bs⟩

theorem streamsFit_ofBytes {kb cb pb : List UInt8} (hk : kb.length < 2 ^ 32)
    (hc : cb.length < 2 ^ 32) (hp : pb.length < 2 ^ 32) :
    VerifierEntries.streamsFit (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes pb) = true := by
  have fit : ∀ bs : List UInt8, bs.length < 2 ^ 32 →
      VerifierEntries.streamFits (WireBridge.ofBytes bs) VerifierEntries.streamLimit = true :=
    fun bs h => VerifierEntries.streamFits_of_len_lt
      (by rw [WireBridge.byteListLen_ofBytes]; omega) (canonicalBytes_ofBytes bs)
  simp only [VerifierEntries.streamsFit, fit kb hk, fit cb hc, fit pb hp, Bool.and_self]

/-- An accepted `verifyFixedHopWith` checked the key digest against `pinned`. -/
theorem pinned_of_verifyFixedHopWith {pinned reserved statement : Digest32Words}
    {vk claims proof : ByteList}
    (h : RecursionEntryKeyed.verifyFixedHopWith pinned reserved statement vk claims proof = 1) :
    RecursionEntryPure.digestWordsEqNat (packDigest (blake3HashBytes vk)) pinned = 1 := by
  unfold RecursionEntryKeyed.verifyFixedHopWith at h
  split at h
  · exact absurd h (by decide)
  · dsimp only at h
    split at h
    · exact absurd h (by decide)
    · rename_i hpin
      have hne : RecursionEntryPure.digestWordsEqNat (packDigest (blake3HashBytes vk)) pinned ≠ 0 :=
        by simpa using hpin
      unfold RecursionEntryPure.digestWordsEqNat at hne ⊢
      split <;> simp_all

theorem byteArray_toList (l : List UInt8) : (ByteArray.mk l.toArray).data.toList = l := by
  simp

/-- The profile `P` admits one claim of the key's longest lookup message, the most the canonical
hop entry accepts (`RecursionEntryCanon.claimsHopOk`). -/
def hopClaimsBoundOk (P : Profile) (k : Key) : Bool :=
  decide (1 ≤ P.bounds.claims) &&
    decide (max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) ≤ P.bounds.len)

/-- **The claims bound of an accepted canonical hop**: the header claims of the batch CertiFRI
decodes from the accepted proof bytes are within `P`'s claim bounds. -/
theorem hopClaims_of_fixedHopCanon {pinned reserved statement : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest} {P : Profile}
    (hacc : RecursionEntryCanon.verifyFixedHopWithCanon pinned reserved statement
      (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hcb : hopClaimsBoundOk P k = true) :
    ∀ a, decodeBatchPinned pb = some a → ∀ h ∈ a.batch.preamble.headers,
      h.claims.size ≤ P.bounds.claims ∧ ∀ c ∈ h.claims, c.size ≤ P.bounds.len := by
  simp only [hopClaimsBoundOk, Bool.and_eq_true, decide_eq_true_eq] at hcb
  obtain ⟨hw, -, -, -, hcl⟩ := RecursionEntryCanon.verifyFixedHopWithCanon_spec hacc
  have hroot := WireBridge.Hop.root_of_verifyBatchBytesCore
    (WireBridge.Hop.verifyBatchBytesCore_of_fixedHop hw)
  intro a ha
  obtain ⟨hp1, -, -, a', ha', hrelB⟩ := WireBridge.Hop.root_pinned_decode hroot hk hS
  rw [ha] at ha'
  cases ha'
  obtain ⟨hrel, -, -, -⟩ := WireBridge.verifyRootBytesWithFloor_decoders hroot hk
  obtain ⟨-, -, hvb, hsame⟩ := WireBridge.verifyRootBytesWithFloor_assertClaims hroot
  rw [hp1] at hvb hsame
  rw [WireBridge.verifyBatchWithFloor_claims hvb] at hsame
  have heq := (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp hsame
  have hflat := WireBridge.claimsRel_batchClaims _ _ hrelB.1.1
  rw [heq] at hflat
  have hone : WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
      (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val = 1 := by
    unfold RecursionEntryCanon.ClaimsHopBytes at hcl
    rcases RecursionEntryCanon.claimsHopOk_spec hcl with h0 | ⟨c, h0, hc⟩
    · rw [h0]; rfl
    · rw [h0]; simp [WireBridge.claimsAtMostOneOk, hc]
  obtain ⟨hA1, hAl⟩ := WireBridge.claimsRel_le hone hflat
  rw [WireBridge.messageLenMax_eq_maxLookupLen hrel] at hAl
  intro h hh
  have hx := WireBridge.headers_of_flatMap_le hA1 hAl h (Array.mem_toList_iff.mpr hh)
  exact ⟨hx.1.trans hcb.1, fun c hc => (hx.2 c (Array.mem_toList_iff.mpr hc)).trans hcb.2⟩

/-- What an accepted outer proof of the canonical fixed hop says about its child at `(a, b)`:
child bytes `cb`, `pb` under the pinned child key `vkC`, accepted by the pinned fixed-hop
verifier on `(a, b)` with canonical schedule, hop shape and quotient domain, accepted by
CertiFRI's strong pinned verifier, with the child key under CertiFRI's 124-bit statement. -/
def ChildHop124 (pinned : Digest32Words) (P : Profile) (vkC : ByteArray) (k : Key)
    (S : System Goldilocks Digest) (T : FixedTrace Goldilocks) (a b : Digest8) : Prop :=
  ∃ cb pb : List UInt8,
    RecursionEntryKeyed.verifyFixedHopWith pinned (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes vkC.data.toList) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 ∧
      RecursionEntryCanon.ScheduleCanonicalBytes (WireBridge.ofBytes vkC.data.toList)
        (WireBridge.ofBytes pb) ∧
      RecursionEntryCanon.HopShapeBytes (WireBridge.ofBytes vkC.data.toList)
        (WireBridge.ofBytes pb) ∧
      RecursionEntryCanon.QuotientDomainBytes (WireBridge.ofBytes vkC.data.toList)
        (WireBridge.ofBytes pb) ∧
      P.verifyBytesPinned vkC (ByteArray.mk cb.toArray) (Wire.encodeMessages #[])
        (ByteArray.mk pb.toArray) = true ∧
      WireBridge.Hop.HopSound124Imported P vkC k S T

private theorem child124_of_keyStreams
    {pinned : Digest32Words} {a b : Digest8} {P : Profile} {pre : Preset}
    {vkC : ByteArray} {k : Key} {S : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {cb pb : List UInt8}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hk : decodeKey vkC = some k) (hS : k.toPinnedSystem = some S)
    (hsys : KeyChecks.pinnedSysOk P pre S false true = true)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    (hshards : P.bounds.shards = 1)
    (hrows : WireBridge.Hop.oneShardRowsKeyOk S P.bounds = true)
    (hchk : P.keyChecksPinnedImported pre vkC T false true = true)
    (hcb : hopClaimsBoundOk P k = true)
    (hkl : vkC.data.toList.length < 2 ^ 32) (hcl : cb.length < 2 ^ 32)
    (hpl : pb.length < 2 ^ 32)
    (hacc : RecursionEntryCanon.verifyFixedHopWithCanon pinned (digest32OfDigest8 a)
      (digest32OfDigest8 b) (WireBridge.ofBytes vkC.data.toList)
      (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1) :
    ChildHop124 pinned P vkC k S T a b := by
  obtain ⟨hwith, hsched, hshape, hqd, -⟩ := RecursionEntryCanon.verifyFixedHopWithCanon_spec hacc
  have hfit := streamsFit_ofBytes hkl hcl hpl
  rw [← byteArray_toList cb, ← byteArray_toList pb] at hacc hfit
  obtain ⟨hver, hsound⟩ := WireBridge.Hop.hopSound124_of_fixedHopCanon P hpre hacc hfit hk hS
    hsys hgate hstmt htb hshards hrows (hopClaims_of_fixedHopCanon hacc hk hS hcb) hchk
  exact ⟨cb, pb, hwith, hsched, hshape, hqd, hver, hsound⟩

/-- **Compiled canonical fixed-hop entry to its child at 124 bits.** -/
theorem fixedHopCanon_child124 {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (hfront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (harity : rootDeclaredArityOk front.levels.src i 5 = true)
    {pinned : Digest32Words}
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit
      (RecursionEntryCanon.verifyFixedHopWithCanon pinned))
    (P : Profile) {pre : Preset} (hpre : pre = .balanced ∨ pre = .ultraZk)
    {vkC : ByteArray} {k : Key} {S : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : decodeKey vkC = some k) (hS : k.toPinnedSystem = some S)
    (hsys : KeyChecks.pinnedSysOk P pre S false true = true)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    (hshards : P.bounds.shards = 1)
    (hrows : WireBridge.Hop.oneShardRowsKeyOk S P.bounds = true)
    (hchk : P.keyChecksPinnedImported pre vkC T false true = true)
    (hbind : ∀ kb : List UInt8, RecursionEntryPure.digestWordsEqNat
      (packDigest (blake3HashBytes (WireBridge.ofBytes kb))) pinned = 1 → kb = vkC.data.toList)
    (hcb : hopClaimsBoundOk P k = true)
    {a b : Digest8} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world entry
      [digestValue a, digestValue b] h (.tuple []) h') :
    ChildHop124 pinned P vkC k S T a b := by
  obtain ⟨kb, cb, pb, hkl, hcl, hpl, hacc⟩ :=
    entry_eval_sound_of_rootSat_checked c hNoFuel hfront harity hsat ev
  have hkb := hbind kb (pinned_of_verifyFixedHopWith (RecursionEntryCanon.verifyFixedHopWithCanon_spec hacc).1)
  subst hkb
  exact child124_of_keyStreams hpre hk hS hsys hgate hstmt htb hshards hrows hchk hcb
    hkl hcl hpl hacc

open Ix.Cert.MultiStark.FixedTables (hopOneShardProfile)

/-- An accepted fixed hop with an admitted predecessor key either verifies the predecessor's
claim at its one-shard profile or supplies distinct key bytes with the same BLAKE3 digest.
The collision witness is the bounded key stream from the accepting execution. -/
theorem fixedHopCanon_checkedKey {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (hfront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (harity : rootDeclaredArityOk front.levels.src i 5 = true)
    {pinned : Digest32Words}
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit
      (RecursionEntryCanon.verifyFixedHopWithCanon pinned))
    {vk trace : ByteArray} {k : Key} (hk : decodeKey vk = some k)
    (hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk k = false)
    (hkey : Ix.Cert.MultiStark.FixedTables.programKeyCheckHopOneShard vk trace = true)
    (hcb : hopClaimsBoundOk (hopOneShardProfile k) k = true)
    (hpin : packDigest (blake3HashBytes (WireBridge.ofBytes vk.data.toList)) = pinned)
    {a b : Digest8} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world entry
      [digestValue a, digestValue b] h (.tuple []) h') :
    (∃ S T, k.toPinnedSystem = some S ∧
      Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes trace = some T ∧
      ChildHop124 pinned (hopOneShardProfile k) vk k S T a b) ∨
    (∃ kb cb pb : List UInt8, kb ≠ vk.data.toList ∧ kb.length < 2 ^ 32 ∧
      cb.length < 2 ^ 32 ∧ pb.length < 2 ^ 32 ∧
      RecursionEntryCanon.verifyFixedHopWithCanon pinned (digest32OfDigest8 a)
        (digest32OfDigest8 b) (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 ∧
      blake3HashBytes (WireBridge.ofBytes kb) = blake3HashBytes (WireBridge.ofBytes vk.data.toList)) := by
  obtain ⟨kb, cb, pb, hkl, hcl, hpl, hacc⟩ :=
    entry_eval_sound_of_rootSat_checked c hNoFuel hfront harity hsat ev
  by_cases hsame : kb = vk.data.toList
  · subst kb
    obtain ⟨k', pre, T, S, hk', hT, hS, _, hpre, hbranch, htb, hrows⟩ :=
      Ix.Cert.MultiStark.FixedTables.programKeyCheckHopTraceWith_spec hkey
    rw [hk] at hk'
    cases hk'
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, hchk⟩
    · simp [hfixed] at hnf
    · have hsys := hchk
      simp only [Profile.keyChecksPinnedImported, hk, hS, Bool.and_eq_true] at hsys
      exact Or.inl ⟨S, T, hS, hT, child124_of_keyStreams hpre hk hS hsys.1.2 hsys.2 rfl
        htb rfl hrows hchk hcb hkl hcl hpl hacc⟩
  · have hwords := (WireBridge.digestWordsEqNat_eq_one_iff _ _).mp
      (pinned_of_verifyFixedHopWith (RecursionEntryCanon.verifyFixedHopWithCanon_spec hacc).1)
    exact Or.inr ⟨kb, cb, pb, hsame, hkl, hcl, hpl, hacc,
      (AggregateSpec.packDigest_eq_iff _ _).mp (hwords.trans hpin.symm)⟩

/-- The outer proof system's contract on the entry: for every property `post` that every
unit-returning call of `entry` on `(a, b)` in `world` establishes, the failure probability
`fail post` (acceptance of an outer proof claiming some `(a, b)` with `¬ post a b`) is at most
`ε`. -/
def OuterEntryBound (world : World CompiledSourceLink.F) (entry : String)
    (fail : (Digest8 → Digest8 → Prop) → ℝ) (ε : ℝ) : Prop :=
  ∀ post : Digest8 → Digest8 → Prop,
    (∀ (a b : Digest8) (h h' : Heap CompiledSourceLink.F),
      EvalFn world entry [digestValue a, digestValue b] h (.tuple []) h' → post a b) →
    fail post ≤ ε

/-- **The outer hop bound carried to the child.** Under the outer contract of the compiled
canonical fixed-hop entry in the gate link's world, the probability that the outer proof is
accepted with a claim `(a, b)` whose child does not satisfy `ChildHop124` is at most `ε`. -/
theorem fixedHopCanon_outer_bound {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (hfront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (harity : rootDeclaredArityOk front.levels.src i 5 = true)
    {pinned : Digest32Words}
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit
      (RecursionEntryCanon.verifyFixedHopWithCanon pinned))
    (P : Profile) {pre : Preset} (hpre : pre = .balanced ∨ pre = .ultraZk)
    {vkC : ByteArray} {k : Key} {S : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : decodeKey vkC = some k) (hS : k.toPinnedSystem = some S)
    (hsys : KeyChecks.pinnedSysOk P pre S false true = true)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    (hshards : P.bounds.shards = 1)
    (hrows : WireBridge.Hop.oneShardRowsKeyOk S P.bounds = true)
    (hchk : P.keyChecksPinnedImported pre vkC T false true = true)
    (hbind : ∀ kb : List UInt8, RecursionEntryPure.digestWordsEqNat
      (packDigest (blake3HashBytes (WireBridge.ofBytes kb))) pinned = 1 → kb = vkC.data.toList)
    (hcb : hopClaimsBoundOk P k = true)
    {fail : (Digest8 → Digest8 → Prop) → ℝ} {ε : ℝ}
    (outer : OuterEntryBound c.linked.prepared.environment.source.world entry fail ε) :
    fail (ChildHop124 pinned P vkC k S T) ≤ ε :=
  outer _ fun _ _ _ _ ev => fixedHopCanon_child124 c hNoFuel hfront harity hsat P hpre hk hS hsys
    hgate hstmt htb hshards hrows hchk hbind hcb ev

/-- info: 'IxCC.AiurBackend.HopFixedHopFinal.fixedHopCanon_checkedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedHopCanon_checkedKey

end IxCC.AiurBackend.HopFixedHopFinal
