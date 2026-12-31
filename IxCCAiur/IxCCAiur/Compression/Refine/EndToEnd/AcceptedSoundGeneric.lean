import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
import IxCCAiur.Compression.Refine.EndToEnd.AcceptedSoundFixed
import Ix.Cert.Aggr.EntryGatedWeak
import Ix.Cert.Aggr.RelativizedRom

/-! # `AcceptedSound` for generic (envelope-based / dynamic-key) aggregation inner nodes

Proves `Ix.Cert.Aggr.Recursion.AcceptedSound` (plus the matching
`MultiStarkAggrPcd.AggregateExecutionRelFor` / `AggrWitnessedRelFor` adapters, a parametric
123-bit relativized-ROM PCD corollary, and the strong-verifier twin) for the generic
envelope-based compiled aggregation system `(source, entry)` over any allowed-program blob,
under `Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak` (definitionally equal to
`Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak` and to
`(twoKeyRecSystemWeak ...).gate (aggrEntryGate kA kV idxA)`).

No `ChildKnowledgeAfter` hypothesis and no externally supplied child list appear. For every
accepted aggregation-family node with a valid extracted base-field witness (`twoKeyGood`),
the named selector `genericWeakSelector` extracts an observed unit-returning source call, its
valid `WidthROM` (`≤ 2 ^ 39`) and retained field-argument bound, the claims-bound
`LocalExecution` (covering all 19 aggregation shapes `0..18`), and the child list
`slotNodes s` (length at most `2`). Unlike the fixed-key path in `AcceptedSoundFixed`, the
envelope path carries neither a retention-failure disjunct nor a rejection-sampling disjunct
in its inner-node predicate `GenericInnerWitnessed`.

## Whole-batch versus non-whole-batch shapes

`CompiledIxVMAggrExecution.WholeBatch s` holds on the 15 shapes `0..9`, `13..16`, and `18`,
where `generic_child_weakAccepted` upgrades every child `c ∈ slotNodes s` to
`familyGateWeak`, `batchPolicyOk`, `verifyBytesPinnedWeakOf keyedDigest`, and (when
`kind = 1`) `checkEntry ap.aggrIdx c = true`.

The four remaining shapes (`10`, `11`, `12`, `17`) are outside `WholeBatch` and are handled
honestly by `nonWholeBatch_shape_of_execution`:
* **Shape `10` (range leaf):** verifies shard proofs of `[lo, hi)` piecewise against
  `s.rangeVkBytes` and `s.rangePreambleBytes`; neither `s.child0` nor `s.child1` is verified as
  a whole batch (even though `slotNodes s` syntactically lists `[childNode s.child0, childNode s.child1]`).
* **Shape `11` (range join):** both `s.child0` and `s.child1` are whole-batch verified recursive
  (`kind = 1`) aggregation children (`ChildResult` holds for both, upgraded by
  `generic_child_weakAccepted_rangeJoin`).
* **Shape `12` (range root):** `s.child0` is a whole-batch verified recursive (`kind = 1`)
  aggregation child carrying the tiled `[0, k)` range claim (`ChildResult` holds for
  `childNode s.child0`, upgraded by `generic_child_weakAccepted_rangeRoot_left`); `s.child1` is
  not verified as a whole batch, while `s.rangeVkBytes` is pinned to `ap.ixvmVkDigest`.
* **Shape `17` (dynamic link):** `s.child0` is an external STARK proof (`PureVerifiedChild`)
  passing `Shape17SecurityEnvelopeOk` under an arbitrary key exposed in `s.outputBytes` (not
  pinned to `ap.ixvmVkDigest` or `ap.selfVkDigest`); `s.child1` is checked only as an optional
  bridge certificate when `(aggrParseDynamicLink s.outputBytes).bridge` is `.someBridge`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.AcceptedSoundGeneric

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey encodeKey_of_decodeKey PinnedBatch)
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionPcdIx Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.RecursionPinnedTight (twoKeyLoad)
open Ix.Cert.Aggr.MultiStarkAggrPcd
  (AggregateExecutionRelFor AggrWitnessedRelFor familyGateWeak twoKeyVerifierWeak
   twoKeyRecSystemWeak verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak
   leafFactsWithCap_max_iff vmChildStatement_of_withCap)
open Ix.Cert.Aggr.RelativizedRom
  (Relativized RelativizedValid ValidTreeOracleConsistent resolveTree
   twoKeyEntryWeak_relativized_pcd_bits_123)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Refine.Aggr (wordsV)
open Refine (natV)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)
open Refine.EndToEnd.CompiledIxVMAggrExtract (PcdAggrTreeLeavesInPcd8)
open Refine.EndToEnd.CompiledIxVMAggrExtract
  (childNode slotNodes BoundClaim LocalExecution localExecution_iff)
open Refine.EndToEnd.CompiledIxVMAggrChecks
  (allowedDigest checkKeys vm_of_key select checkVisits checkObserved extract_of_observations)
open Refine.EndToEnd.CompiledIxVMAggrExecution
  (VerifiedNode checkEntry checkChildKey ChildClaim childWidth ChildResult WholeBatch
   children_of_execution observations_of_deployed verifiedNode_of_entry_accepted
   entryClaimOk_eq_checkEntry)
open Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
  (CheckedBatchWeak VerifiedNodeWeak verifiedNodeWeak_of_accepts_good
   verifiedNodeWeak_of_entry_accepted checkedBatchWeak_of_verifiedWeak
   factsOf_accepted_weak checkEntry_of_accepted_weak child_gatesWeak_of_childAccepted_sizeLt)
open Refine.EndToEnd.AcceptedSoundFixed (claimArgsOf claimArgsOf_of_boundClaim)
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec WireBridge

open private verified_child
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution

/-! ## System alignment and basic extraction helpers -/

/-- `EntryGatedWeak.twoKeyEntryRecSystemWeak` and `RelativizedRom.twoKeyEntryRecSystemWeak`
are definitionally equal, both unfolding to `(twoKeyRecSystemWeak ...).gate (aggrEntryGate kA kV idxA)`. -/
theorem twoKeyEntryRecSystemWeak_eq_relativized (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV
      children calls =
    Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV
      children calls :=
  rfl

/-- Every `slotNodes s` list contains at most two child nodes. -/
theorem slotNodes_length_le_two (s : AggrStepWitness) : (slotNodes s).length ≤ 2 := by
  unfold slotNodes
  split <;> simp

private theorem digestValue_eq_wordsV (d : Digest8) :
    IxVM.Refinement.digest8Value d = wordsV (digest32OfDigest8 d) := by
  change Value.tuple [Value.field (d 0), .field (d 1), .field (d 2), .field (d 3),
    .field (d 4), .field (d 5), .field (d 6), .field (d 7)] = _
  simp only [wordsV, digest32OfDigest8, natV, ZMod.natCast_zmod_val]

private theorem pruneLeaves_eq_self_of_not_aggr {kA kV : Key}
    {children : Log ByteAns → ByteNode → List ByteNode}
    (h : ∀ l n, ¬ IsAggrNode kA kV n → children l n = []) :
    pruneLeaves (IsVmNode kA kV) children = children := by
  funext l n
  unfold pruneLeaves
  split
  · next hV => exact (h l n fun hA => by cases hA.symm.trans hV).symm
  · rfl

/-- Simultaneously extract the unit-returning observed derivation, valid `WidthROM` (`≤ 2 ^ 39`),
and retained field-argument bound from a single `CheckedBatchWeak`. -/
theorem checkedBatchWeak_unit_obs_call {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (link : DigestLink source entry key sys T index)
    (unit : link.result = .tuple [])
    (batch : CheckedBatchWeak key sys T index a b bytes) :
    ∃ (heap : Heap Fp) (cs : List (Call Fp)),
      ObsFn source.world entry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b]
        [] (.tuple []) heap cs ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (link.cert.compiled.traceROM rom) cs) ∧
      FieldArgsBoundedOn link.cert.compiled.Retained cs (2 ^ 39) := by
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted_weak batch.system
    batch.fixedRoot roundTrip (Stark.System.admissible_sound batch.admissible).1 acc batch.policy
  obtain ⟨rom, table, valid, hromLen, size, checked⟩ := memoFacts_of_fieldPlainBase link
    batch.statement msg rows heights two budget (claims _ _ batch.claims)
  have decoded := link.decoded
  rw [unit] at decoded
  obtain ⟨_, heap, cs, -, obs, rep, carried, -, -, bounded⟩ :=
    link.cert.prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed
      link.cert.compiled link.cert.depthCertified link.cert.bitsLe24 link.cert.plan
      link.cert.wellFormedActivation (List.mem_singleton.mpr rfl) valid
      (link.signed _) (link.rooted _) (link.outside _) size checked (link.arguments _) decoded
  cases rep with
  | tuple items =>
    cases items
    exact ⟨heap, cs, (tupleArgs_digestPair a b) ▸ obs, ⟨rom, valid, hromLen, carried⟩, bounded⟩

/-! ## Child-gate bridge (whole-batch and non-whole-batch shapes) -/

/-- `ChildClaim` uniquely determines the child's kind (`0` or `1`) from its claim width (`10` vs `18`). -/
theorem childClaim_kind_unique {ap : AllowedParams} {ad : Digest32Words} {c : ByteNode}
    {k₁ k₂ : Nat} {d₁ d₂ : Digest32Words}
    (h₁ : ChildClaim ap ad c k₁ d₁) (h₂ : ChildClaim ap ad c k₂ d₂) : k₁ = k₂ := by
  rcases h₁ with ⟨rfl, d, ⟨r₁, hr₁, hw₁⟩, _⟩ | ⟨rfl, a, b, ⟨r₁, hr₁, hw₁⟩, _, _⟩ <;>
    rcases h₂ with ⟨rfl, d', ⟨r₂, hr₂, hw₂⟩, _⟩ | ⟨rfl, a', b', ⟨r₂, hr₂, hw₂⟩, _, _⟩
  · rfl
  · cases hr₁.symm.trans hr₂
    have he := congrArg List.length (hw₁.symm.trans hw₂)
    simp [claimFp8, claimFpOf_digestPair] at he
  · cases hr₁.symm.trans hr₂
    have he := congrArg List.length (hw₁.symm.trans hw₂)
    simp [claimFp8, claimFpOf_digestPair] at he
  · rfl

/-- Upgrade a `ChildResult` on a decoded key `k` with a single preprocessed commitment to
`familyGateWeak`, `batchPolicyOk`, `verifyBytesPinnedWeakOf keyedDigest`, and (for recursive
children, `kind = 1`) `checkEntry ap.aggrIdx c = true`, reusing `ChildResult.family`. -/
theorem childResult_weakAccepted {ap : AllowedParams} {ad : Digest32Words} {c : ByteNode}
    {k : Key} {root : Digest}
    (h : ChildResult ap ad c)
    (hk : decodeKey c.1 = some k)
    (hr : k.preprocessedCommit = some #[root]) :
    ∃ kind dig, ChildClaim ap ad c kind dig ∧
      (checkChildKey c.1 (childWidth kind) = true →
        familyGateWeak (aiurProfile k) k proofMessagesBytes c = true ∧
        batchPolicyOk k (proofMessagesBytes c.2.2) c.2.2 = true ∧
        (kind = 1 → checkEntry ap.aggrIdx c = true) ∧
        (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
          c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true) := by
  have hkeq : c.1 = encodeKey k := (encodeKey_of_decodeKey hk).symm
  obtain ⟨kind, dig, hcl, hfam⟩ := ChildResult.family h hkeq hk hr
  obtain ⟨kind', dig', hcl', _, hweak⟩ := h
  have hke : kind = kind' := childClaim_kind_unique hcl hcl'
  refine ⟨kind, dig, hcl, fun ok => ?_⟩
  obtain ⟨hfg, hpol, hentry⟩ := hfam ok
  have hdec' : decodeKey (encodeKey k) = some k := hkeq ▸ hk
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hk hdec' (hweak (hke ▸ ok))
  rw [← hkeq] at hv
  exact ⟨hfg, hpol, hentry, hv⟩

/-- Whole-batch child-gate bridge: for any `LocalExecution` satisfying `WholeBatch s`
(shapes `0..9`, `13..16`, `18`), every child `c ∈ slotNodes s` whose key decodes to `k`
with a single preprocessed commitment passes `familyGateWeak`, `batchPolicyOk`,
`checkEntry ap.aggrIdx c` (when `kind = 1`), and `verifyBytesPinnedWeakOf keyedDigest`
once `checkChildKey c.1 (childWidth kind) = true`. -/
theorem generic_child_weakAccepted {source : Generic.Source Fp} {entry : String}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {s : AggrStepWitness}
    (exec : LocalExecution source entry idxA n ad od s)
    (whole : WholeBatch s) :
    let ap := (parseAllowedBlob ad s.allowedBytes).val
    ∀ c ∈ slotNodes s,
      ∀ {k : Key} {root : Digest},
        decodeKey c.1 = some k →
        k.preprocessedCommit = some #[root] →
        ∃ kind dig, ChildClaim ap ad c kind dig ∧
          (checkChildKey c.1 (childWidth kind) = true →
            familyGateWeak (aiurProfile k) k proofMessagesBytes c = true ∧
            batchPolicyOk k (proofMessagesBytes c.2.2) c.2.2 = true ∧
            (kind = 1 → checkEntry ap.aggrIdx c = true) ∧
            (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
              c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true) :=
  fun c hc _ _ hk hr => childResult_weakAccepted (children_of_execution exec whole c hc) hk hr

/-- Size-bounded counterpart reusing `child_gatesWeak_of_childAccepted_sizeLt` directly from
`aggrVerifyChildBytes = 1` and `ChildClaim` under `c.1.size < 2 ^ 40` and `c.2.2.size < 2 ^ 40`
(no `streamsFit` guard on `c.2.1` is required). -/
theorem generic_child_weakAccepted_of_sizeLt {ap : AllowedParams} {ad dig : Digest32Words}
    {c : ByteNode} {kind : Nat} {k : Key} {root : Digest}
    (hcl : ChildClaim ap ad c kind dig)
    (hacc : RecursionEntryPure.aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest
      (ofUInt8List c.1.data.toList) (ofUInt8List c.2.1.data.toList)
      (ofUInt8List c.2.2.data.toList) = 1)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hone : (aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen (aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim =
      childWidth kind)
    (hk : decodeKey c.1 = some k) (hr : k.preprocessedCommit = some #[root])
    (hchk : checkChildKey c.1 (childWidth kind) = true) :
    verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true ∧
    familyGateWeak (aiurProfile k) k proofMessagesBytes c = true ∧
    batchPolicyOk k (proofMessagesBytes c.2.2) c.2.2 = true ∧
    (kind = 1 → checkEntry ap.aggrIdx c = true) ∧
    (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
      c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true := by
  simp only [checkChildKey, hk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨hkey, hunseg⟩, hwt⟩, hbounds⟩, hclaimLen⟩ := hchk
  obtain ⟨hweak, hv, hfg, hpol⟩ := child_gatesWeak_of_childAccepted_sizeLt ⟨kind, hacc⟩
    hkb hpb hone hlen hk hr hkey hunseg hwt hbounds hclaimLen
  refine ⟨hweak, hfg, hpol, fun hk1 => ?_, hv⟩
  rcases hcl with ⟨h0, _⟩ | ⟨_, a, b, ⟨row, hdec, hws⟩, _, _⟩
  · omega
  · rw [claimFpOf_digestPair] at hws
    exact checkEntry_of_accepted_weak hv hdec hws (by simp)

/-- Per-shape summary for the four aggregation shapes outside `WholeBatch` (`10`, `11`, `12`, `17`). -/
def NonWholeBatchFacts (ad od : Digest32Words) (s : AggrStepWitness) : Prop :=
  let ap := (parseAllowedBlob ad s.allowedBytes).val
  match s.shape with
  | 10 =>
      verifyShapeRangeLeaf 1 ap od s = 1 ∧
      packDigest (blake3HashBytes s.rangeVkBytes) = ap.ixvmVkDigest ∧
      (readSystem s.rangeVkBytes).ok = 1
  | 11 =>
      verifyShapeRangeJoin 1 ap ad od s = 1 ∧
      ChildResult ap ad (childNode s.child0) ∧
      ChildResult ap ad (childNode s.child1)
  | 12 =>
      verifyShapeRangeRoot 1 ap ad od s = 1 ∧
      ChildResult ap ad (childNode s.child0) ∧
      packDigest (blake3HashBytes s.rangeVkBytes) = ap.ixvmVkDigest ∧
      (readSystem s.rangeVkBytes).ok = 1
  | 17 =>
      verifyShapeDynamicLink 1 ap ad od s = 1 ∧
      PureVerifiedChild s.child0 ∧
      Ix.Cert.Aggr.Shape17SecurityEnvelopeOk (toStarkParams (readSystem s.child0.vkBytes).val.params)
  | _ => False

/-- Every `LocalExecution` whose shape lies outside `WholeBatch` has shape `10`, `11`, `12`, or `17`
and satisfies `NonWholeBatchFacts`. -/
theorem nonWholeBatch_shape_of_execution {source : Generic.Source Fp} {entry : String}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {s : AggrStepWitness}
    (exec : LocalExecution source entry idxA n ad od s)
    (hnot : ¬ WholeBatch s) :
    (s.shape = 10 ∨ s.shape = 11 ∨ s.shape = 12 ∨ s.shape = 17) ∧
    NonWholeBatchFacts ad od s := by
  obtain ⟨_, _, _, rfl, rfl, _, _, _, _, fit, step⟩ := localExecution_iff.mp exec
  simp only [VerifierEntries.aggrStreamsFit, Bool.and_eq_true] at fit
  have hlt := step.shape_lt_19
  have hp := step.shape_post
  have hcases : s.shape = 10 ∨ s.shape = 11 ∨ s.shape = 12 ∨ s.shape = 17 := by
    unfold WholeBatch at hnot
    omega
  refine ⟨hcases, ?_⟩
  rcases hcases with hs | hs | hs | hs
  · simp only [NonWholeBatchFacts, hs] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · simp only [NonWholeBatchFacts, hs] at hp ⊢
    exact ⟨hp.1, verified_child fit.1.1 ⟨.inr rfl, _, hp.2.1⟩,
      verified_child fit.1.2 ⟨.inr rfl, _, hp.2.2.1⟩⟩
  · simp only [NonWholeBatchFacts, hs] at hp ⊢
    exact ⟨hp.1, verified_child fit.1.1 ⟨.inr rfl, _, hp.2.1⟩, hp.2.2.1, hp.2.2.2⟩
  · simp only [NonWholeBatchFacts, hs] at hp ⊢
    exact hp

/-- On shape `11` (range join), both `slotNodes s` children are whole-batch verified recursive
children and upgrade through `childResult_weakAccepted`. -/
theorem generic_child_weakAccepted_rangeJoin {source : Generic.Source Fp} {entry : String}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {s : AggrStepWitness}
    (exec : LocalExecution source entry idxA n ad od s) (hs : s.shape = 11) :
    let ap := (parseAllowedBlob ad s.allowedBytes).val
    ∀ c ∈ slotNodes s,
      ∀ {k : Key} {root : Digest},
        decodeKey c.1 = some k →
        k.preprocessedCommit = some #[root] →
        ∃ kind dig, ChildClaim ap ad c kind dig ∧
          (checkChildKey c.1 (childWidth kind) = true →
            familyGateWeak (aiurProfile k) k proofMessagesBytes c = true ∧
            batchPolicyOk k (proofMessagesBytes c.2.2) c.2.2 = true ∧
            (kind = 1 → checkEntry ap.aggrIdx c = true) ∧
            (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
              c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true) := by
  have hnw : ¬ WholeBatch s := by simp [WholeBatch, hs]
  obtain ⟨_, hfacts⟩ := nonWholeBatch_shape_of_execution exec hnw
  simp only [NonWholeBatchFacts, hs] at hfacts
  dsimp only
  intro c hc _ _ hk hr
  simp only [slotNodes, hs, show ¬ (11 < 2) by omega, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact childResult_weakAccepted hfacts.2.1 hk hr
  · exact childResult_weakAccepted hfacts.2.2 hk hr

/-- On shape `12` (range root), the left child `childNode s.child0` (the recursive range
aggregation proof) upgrades through `childResult_weakAccepted`. -/
theorem generic_child_weakAccepted_rangeRoot_left {source : Generic.Source Fp} {entry : String}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {s : AggrStepWitness}
    (exec : LocalExecution source entry idxA n ad od s) (hs : s.shape = 12)
    {k : Key} {root : Digest}
    (hk : decodeKey (childNode s.child0).1 = some k)
    (hr : k.preprocessedCommit = some #[root]) :
    let ap := (parseAllowedBlob ad s.allowedBytes).val
    ∃ kind dig, ChildClaim ap ad (childNode s.child0) kind dig ∧
      (checkChildKey (childNode s.child0).1 (childWidth kind) = true →
        familyGateWeak (aiurProfile k) k proofMessagesBytes (childNode s.child0) = true ∧
        batchPolicyOk k (proofMessagesBytes (childNode s.child0).2.2)
          (childNode s.child0).2.2 = true ∧
        (kind = 1 → checkEntry ap.aggrIdx (childNode s.child0) = true) ∧
        (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
          (childNode s.child0).1 (childNode s.child0).2.1
          (proofMessagesBytes (childNode s.child0).2.2) (childNode s.child0).2.2 = true) := by
  have hnw : ¬ WholeBatch s := by simp [WholeBatch, hs]
  obtain ⟨_, hfacts⟩ := nonWholeBatch_shape_of_execution exec hnw
  simp only [NonWholeBatchFacts, hs] at hfacts
  exact childResult_weakAccepted hfacts.2.1 hk hr

/-! ## Inner-node witness predicates -/

/-- Inner-node witness specification for a generic envelope-based compiled aggregator
`(source, entry)` against its extracted child list `children`.

The node is in the aggregation family and carries a claims-bound `LocalExecution` (covering all
19 shapes `0..18`), `children = slotNodes s` with length at most `2`, and `ChildResult` on
every child whenever `WholeBatch s` holds (`0..9`, `13..16`, `18`). Shapes `10`, `11`, `12`,
and `17` are covered directly via `nonWholeBatch_shape_of_execution`. -/
def GenericInnerWitnessed (source : Generic.Source Fp) (entry : String)
    (kA kV : Key) (idxA : Nat) (n : ByteNode) (children : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
  ∃ ad od s,
    LocalExecution source entry idxA n ad od s ∧
    children = slotNodes s ∧
    children.length ≤ 2 ∧
    (WholeBatch s → ∀ c ∈ children,
      ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c)

/-- Call-trace-indexed child relation matching `MultiStarkAggrPcd.AggregateExecutionRelFor`
and `AggrWitnessedRelFor` for the generic envelope-based aggregator `(source, entry)`. -/
def GenericExecChildren (source : Generic.Source Fp) (entry : String)
    {idA : String → Except String Nat}
    (certA : CompiledCertOf source entry idA)
    (cs : List (Call Fp)) (children : List ByteNode) : Prop :=
  (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
    CallsInROM (certA.compiled.traceROM rom) cs) ∧
  FieldArgsBoundedOn certA.compiled.Retained cs (2 ^ 39) ∧
  children.length ≤ 2 ∧
  ∃ (a b : Digest8) (heap : Heap Fp) (input : ByteList) (s : AggrStepWitness),
    ObsFn source.world entry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap cs ∧
    AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) input = 1 ∧
    AggrEnvelope.decode input = some s ∧
    children = slotNodes s

/-! ## Self-contained generic weak selector -/

/-- Per-node specification of `(children, raw, traceOf)` on a `VerifiedNodeWeak`. -/
def GenericWeakNodeSpec {source : Generic.Source Fp} {entry : String} (idxA : Nat)
    {idA : String → Except String Nat}
    (certA : CompiledCertOf source entry idA)
    (children : ByteNode → List ByteNode)
    (raw : ByteNode → Option AggrStepWitness)
    (traceOf : ByteNode → Option (List (Call Fp)))
    (m : ByteNode) : Prop :=
  ∃ (a b : Digest8) (heap : Heap Fp) (cs : List (Call Fp))
    (input : ByteList) (s : AggrStepWitness),
    let ad := digest32OfDigest8 a
    let od := digest32OfDigest8 b
    raw m = some s ∧
    traceOf m = some cs ∧
    children m = slotNodes s ∧
    ClaimsForOf idxA (tupleWords (digestPair a b)) m.2.1 ∧
    ObsFn source.world entry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap cs ∧
    (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
      CallsInROM (certA.compiled.traceROM rom) cs) ∧
    FieldArgsBoundedOn certA.compiled.Retained cs (2 ^ 39) ∧
    AggrEnvelope.verify ad od input = 1 ∧
    AggrEnvelope.decode input = some s ∧
    LocalExecution source entry idxA m ad od s ∧
    (WholeBatch s → ∀ c ∈ slotNodes s,
      ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c)

/-- Propositional contract satisfied by a log-indexed generic selector `(children, raw, traceOf)`
over `VerifiedNodeWeak`. Using `raw l` directly (rather than pre-filtering with a single
`allow` blob) keeps `children l m = slotNodes s` exact on every verified aggregation node,
while `extract_observed` preserves the `checkObserved` / `select allow (raw l)` tree theorem
for any allowed-program blob. -/
structure GenericWeakSelectorSpec {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA : Nat}
    (linkA : DigestLink source entry kA sysA TA idxA)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (raw : Log ByteAns → ByteNode → Option AggrStepWitness)
    (traceOf : Log ByteAns → ByteNode → Option (List (Call Fp))) : Prop where
  children_eq : ∀ l m, children l m =
    match raw l m with | some s => slotNodes s | none => []
  raw_dom : ∀ l m, (raw l m).isSome = true ↔ VerifiedNodeWeak idxA l m hvA hvV
  unverified_none : ∀ l m, ¬ VerifiedNodeWeak idxA l m hvA hvV →
    raw l m = none ∧ traceOf l m = none ∧ children l m = []
  verified_spec : ∀ l m, VerifiedNodeWeak idxA l m hvA hvV →
    GenericWeakNodeSpec idxA linkA.cert (children l) (raw l) (traceOf l) m
  raw_exec : ∀ l m s, raw l m = some s →
    ∃ ad od, LocalExecution source entry idxA m ad od s ∧
      (WholeBatch s → ∀ c ∈ slotNodes s,
        ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c)
  children_le_two : ∀ l m, (children l m).length ≤ 2
  children_of_not_aggr : ∀ l m, ¬ IsAggrNode kA kV m → children l m = []
  extract_observed : ∀ l idxV blob d root,
    checkObserved kA kV idxA idxV blob (raw l) d root = true →
    let allow := ofUInt8List blob.data.toList
    let ad := allowedDigest allow
    ∃ od t, BoundClaim idxA root ad od ∧ verifyAggregateRoot ad od t = 1 ∧
      SubtreesAccepted ad t ∧ PcdAggrTreeLeavesInPcd8 kA kV idxV
        (CompiledIxVMAggrChecks.children (select allow (raw l))) root d l ad t

/-- Bundled log-indexed generic selector `(children, raw, traceOf)` over `VerifiedNodeWeak`,
together with its specification `GenericWeakSelectorSpec`. -/
def GenericWeakSelector {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA : Nat}
    (linkA : DigestLink source entry kA sysA TA idxA) : Type :=
  { t : (Log ByteAns → ByteNode → List ByteNode) ×
        (Log ByteAns → ByteNode → Option AggrStepWitness) ×
        (Log ByteAns → ByteNode → Option (List (Call Fp))) //
    GenericWeakSelectorSpec hvA hvV linkA t.1 t.2.1 t.2.2 }

/-- Concrete child-list selector map `(l, m) ↦ children`. -/
def GenericWeakSelector.children {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    Log ByteAns → ByteNode → List ByteNode :=
  sel.1.1

/-- Extracted raw `AggrStepWitness` observation map for each log `l`. -/
def GenericWeakSelector.raw {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    Log ByteAns → ByteNode → Option AggrStepWitness :=
  sel.1.2.1

/-- Extracted call-trace map for each log `l` and node `m`. -/
def GenericWeakSelector.traceOf {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    Log ByteAns → ByteNode → Option (List (Call Fp)) :=
  sel.1.2.2

/-- Bundled propositional contract of `sel`. -/
theorem GenericWeakSelector.spec {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    GenericWeakSelectorSpec hvA hvV linkA sel.children sel.raw sel.traceOf :=
  sel.2

theorem GenericWeakSelector.children_of_not_aggr {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    ∀ l m, ¬ IsAggrNode kA kV m → sel.children l m = [] :=
  sel.spec.children_of_not_aggr

theorem GenericWeakSelector.children_le_two {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    ∀ l m, (sel.children l m).length ≤ 2 :=
  sel.spec.children_le_two

theorem GenericWeakSelector.verified_spec {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    ∀ l m, VerifiedNodeWeak idxA l m hvA hvV →
      GenericWeakNodeSpec idxA linkA.cert (sel.children l) (sel.raw l) (sel.traceOf l) m :=
  sel.spec.verified_spec

/-- Because `sel.children` already returns `[]` outside `IsAggrNode`, `pruneLeaves` at
`IsVmNode` leaves `sel.children` unchanged. -/
theorem GenericWeakSelector.pruneLeaves_children {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA) :
    pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
  pruneLeaves_eq_self_of_not_aggr sel.children_of_not_aggr

/-- On any node `m` accepted by `checkVisits kA kV (select allow (sel.raw l)) d` under
`checkKeys kA kV = true`, the unfiltered selector `sel.children l m` agrees with the
blob-filtered child map `CompiledIxVMAggrChecks.children (select allow (sel.raw l)) l m`. -/
theorem GenericWeakSelector.children_eq_selected_of_checkVisits
    {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {linkA : DigestLink source entry kA sysA TA idxA}
    (sel : GenericWeakSelector hvA hvV linkA)
    {allow : ByteList} {l : Log ByteAns} {d : Nat} {m : ByteNode}
    (hpins : checkKeys kA kV = true)
    (hvis : checkVisits kA kV (select allow (sel.raw l)) d m = true) :
    sel.children l m = CompiledIxVMAggrChecks.children (select allow (sel.raw l)) l m := by
  have hvm_eq : m.1 = encodeKey kV →
      select allow (sel.raw l) m = none →
      sel.children l m = CompiledIxVMAggrChecks.children (select allow (sel.raw l)) l m := by
    intro hkV hnone
    have hV : IsVmNode kA kV m := vm_of_key hpins hkV
    have hna : ¬ IsAggrNode kA kV m := fun hA => by cases hA.symm.trans hV
    rw [sel.children_of_not_aggr l m hna, CompiledIxVMAggrChecks.children, hnone]
  cases d with
  | zero =>
    simp only [checkVisits, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hvis
    exact hvm_eq (ByteArray.ext hvis.2) hvis.1
  | succ d =>
    rw [checkVisits] at hvis
    cases hs : select allow (sel.raw l) m with
    | none =>
      rw [hs] at hvis
      exact hvm_eq (ByteArray.ext (eq_of_beq hvis)) hs
    | some s =>
      have hraw : sel.raw l m = some s := (Option.filter_eq_some_iff.mp hs).1
      rw [sel.spec.children_eq, hraw, CompiledIxVMAggrChecks.children, hs]

private theorem exists_genericWeakEntry {source : Generic.Source Fp} {entry : String}
    {vkA : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (l : Log ByteAns) (m : ByteNode) :
    ∃ p : Option AggrStepWitness × Option (List (Call Fp)),
      (p.1.isSome = true ↔ VerifiedNodeWeak idxA l m hvA hvV) ∧
      (¬ VerifiedNodeWeak idxA l m hvA hvV → p.1 = none ∧ p.2 = none) ∧
      (VerifiedNodeWeak idxA l m hvA hvV →
        ∃ (a b : Digest8) (heap : Heap Fp) (cs : List (Call Fp))
          (input : ByteList) (s : AggrStepWitness),
          p.1 = some s ∧ p.2 = some cs ∧
          ClaimsForOf idxA (tupleWords (digestPair a b)) m.2.1 ∧
          ObsFn source.world entry
            [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap cs ∧
          (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
            CallsInROM (linkA.cert.compiled.traceROM rom) cs) ∧
          FieldArgsBoundedOn linkA.cert.compiled.Retained cs (2 ^ 39) ∧
          AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) input = 1 ∧
          AggrEnvelope.decode input = some s) := by
  classical
  by_cases hver : VerifiedNodeWeak idxA l m hvA hvV
  · obtain ⟨a, b, batch⟩ := checkedBatchWeak_of_verifiedWeak hdecA hchkA hsA hver
    obtain ⟨heap, cs, hobs, hrom, hbound⟩ := checkedBatchWeak_unit_obs_call linkA unitA batch
    obtain ⟨input, hok⟩ := hEntry hobs.erase
    obtain ⟨s, hdec, _⟩ := (AggrEnvelope.verify_accepts _ _ _).mp hok
    exact ⟨(some s, some cs), iff_of_true rfl hver, fun h => (h hver).elim, fun _ =>
      ⟨a, b, heap, cs, input, s, rfl, rfl, batch.claims, hobs, hrom, hbound, hok, hdec⟩⟩
  · exact ⟨(none, none), iff_of_false (by decide) hver, fun _ => ⟨rfl, rfl⟩,
      fun h => (hver h).elim⟩

/-- Named log-indexed generic selector under the weak pinned verifier. Extracts the decoded
`AggrStepWitness`, observed call trace `cs`, and child list `slotNodes s` of every
`VerifiedNodeWeak` directly from the node itself, with no external child list and no fixed
allowed-program blob. -/
noncomputable def genericWeakSelector {source : Generic.Source Fp} {entry : String}
    {vkA : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry) :
    GenericWeakSelector hvA hvV linkA :=
  let pick (l : Log ByteAns) (m : ByteNode) :=
    Classical.choose (exists_genericWeakEntry hvA hvV hdecA hchkA hsA linkA unitA hEntry l m)
  let hpick (l : Log ByteAns) (m : ByteNode) :=
    Classical.choose_spec (exists_genericWeakEntry hvA hvV hdecA hchkA hsA linkA unitA hEntry l m)
  let raw (l : Log ByteAns) (m : ByteNode) := (pick l m).1
  let traceOf (l : Log ByteAns) (m : ByteNode) := (pick l m).2
  let children (l : Log ByteAns) (m : ByteNode) :=
    match raw l m with | some s => slotNodes s | none => []
  have hrawExec : ∀ l m s, raw l m = some s →
      ∃ ad od, LocalExecution source entry idxA m ad od s := fun l m s hrs => by
    have hver : VerifiedNodeWeak idxA l m hvA hvV :=
      (hpick l m).1.mp (by change (raw l m).isSome = true; rw [hrs]; rfl)
    obtain ⟨a, b, heap, cs, input, s', hrs', _, hcl, hobs, _, _, hok, hdec⟩ :=
      (hpick l m).2.2 hver
    have hss : s' = s := Option.some.inj (hrs'.symm.trans hrs)
    subst hss
    exact ⟨digest32OfDigest8 a, digest32OfDigest8 b,
      a, b, heap, input, hcl, rfl, rfl, hobs.erase, hok, hdec⟩
  have hspec : GenericWeakSelectorSpec hvA hvV linkA children raw traceOf :=
    { children_eq := fun _ _ => rfl
      raw_dom := fun l m => (hpick l m).1
      unverified_none := fun l m h =>
        let ⟨h1, h2⟩ := (hpick l m).2.1 h
        ⟨h1, h2, by
          have h1' : raw l m = none := h1
          dsimp only [children]; rw [h1']⟩
      verified_spec := fun l m h => by
        obtain ⟨a, b, heap, cs, input, s, hsome, htr, hcl, hobs, hrom, hbound, hok, hdec⟩ :=
          (hpick l m).2.2 h
        have hsome' : raw l m = some s := hsome
        have hexec : LocalExecution source entry idxA m
            (digest32OfDigest8 a) (digest32OfDigest8 b) s :=
          ⟨a, b, heap, input, hcl, rfl, rfl, hobs.erase, hok, hdec⟩
        exact ⟨a, b, heap, cs, input, s, hsome', htr,
          by dsimp only [children]; rw [hsome'], hcl, hobs, hrom, hbound, hok, hdec, hexec,
          children_of_execution hexec⟩
      raw_exec := fun l m s hrs =>
        let ⟨ad, od, hexec⟩ := hrawExec l m s hrs
        ⟨ad, od, hexec, children_of_execution hexec⟩
      children_le_two := fun l m => by
        dsimp only [children]
        cases raw l m with
        | none => simp
        | some s => exact slotNodes_length_le_two s
      children_of_not_aggr := fun l m hna => by
        have hnv : ¬ VerifiedNodeWeak idxA l m hvA hvV := fun hv => hna hv.aggr
        have h1' : raw l m = none := ((hpick l m).2.1 hnv).1
        dsimp only [children]; rw [h1']
      extract_observed := fun l _ _ _ _ ok => extract_of_observations ok (hrawExec l) l }
  ⟨(children, raw, traceOf), hspec⟩

/-! ## Headline weak `AcceptedSound` theorems -/

/-- **`AcceptedSound` for entry-gated generic envelope-based aggregation under the weak pinned
verifier** (at `MAX_BATCH_ROWS`), on `EntryGatedWeak.twoKeyEntryRecSystemWeak` with the named
selector `genericWeakSelector`. No `ChildKnowledgeAfter` hypothesis and no external child list
are assumed. -/
theorem acceptedSound_generic_weak {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
    let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
      (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) := by
  intro sel R
  refine Ix.Cert.Aggr.EntryGatedWeak.ix_entry_weak_acceptedSound_max hdecV hchkV hsV ?_
  intro l n hAcc hG hA he
  have hver : VerifiedNodeWeak idxA l n hvA hvV :=
    verifiedNodeWeak_of_accepts_good hA hAcc hG ((entryClaimOk_eq_checkEntry idxA n).symm.trans he)
  obtain ⟨a, b, _, _, _, s, _, _, hch, _, _, _, _, _, _, hexec, hwhole⟩ := sel.verified_spec l n hver
  exact ⟨hA, digest32OfDigest8 a, digest32OfDigest8 b, s, hexec, hch, sel.children_le_two l n,
    fun hw c hc => hwhole hw c (hch ▸ hc)⟩

/-- Corollary targeting `RecursionPcdIx.VmChildStatement` directly (via
`vmChildStatement_of_withCap`). -/
theorem acceptedSound_generic_weak_vmChildStatement {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
    let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
      (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
    AcceptedSound R (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) := by
  intro sel R
  have h := acceptedSound_generic_weak (idxV := idxV) hvA hvV hdecA hchkA hsA linkA unitA hEntry
    hdecV hchkV hsV calls
  exact ⟨fun l n hAcc hG hV => vmChildStatement_of_withCap (h.leaf l n hAcc hG hV), h.inner⟩

/-- Corollary targeting `CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)`. -/
theorem acceptedSound_generic_weak_compiledCap {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
    let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
      (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
    AcceptedSound R (IsVmNode kA kV)
      (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) := by
  intro sel R
  have h := acceptedSound_generic_weak_vmChildStatement (idxV := idxV) hvA hvV hdecA hchkA hsA linkA unitA hEntry
    hdecV hchkV hsV calls
  refine ⟨fun l n hAcc hG hV => ?_, h.inner⟩
  exact (Refine.EndToEnd.CompiledIxVMAggrE2E.vmChildStatementWithCap_2_39_iff
    kA kV sysV TV idxV n).mpr (h.leaf l n hAcc hG hV)

/-! ## `AggregateExecutionRelFor` / `AggrWitnessedRelFor` adapters -/

/-- `MultiStarkAggrPcd.AggregateExecutionRelFor` instantiated on the entry-gated weak generic
system with `genericWeakSelector`. Works for any `preparedA` whose `environment.source = source`
and whose `ixAggrEntry` resolves to `entry`. -/
theorem aggregateExecutionRelFor_generic_weak {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {source : Generic.Source Fp} {entry : String}
    (hsrc : preparedA.environment.source = source)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = entry)
    {vkA : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
    let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
      (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
    AggregateExecutionRelFor preparedA (IsAggrNode kA kV) R claimArgsOf
      (GenericExecChildren source entry linkA.cert) := by
  intro sel R
  refine ⟨fun l n hna => sel.children_of_not_aggr l n hna, fun l n hA hAcc hG => ?_⟩
  have hver := verifiedNodeWeak_of_entry_accepted hA hAcc hG
  obtain ⟨a, b, heap, cs, input, s, _, _, hch, hcl, hobs, hrom, hbound, hok, hdec, _, _⟩ :=
    sel.verified_spec l n hver
  obtain ⟨ent, hfe, hname⟩ := hfind
  have hclaim : BoundClaim idxA n (digest32OfDigest8 a) (digest32OfDigest8 b) :=
    ⟨a, b, hcl, rfl, rfl⟩
  have hpobs : preparedA.ObsFn ixAggrEntry (claimArgsOf n.2.1) (.tuple []) heap cs := by
    refine ⟨ent, hfe, ?_⟩
    rw [claimArgsOf_of_boundClaim hclaim, hname, hsrc,
      ← digestValue_eq_wordsV a, ← digestValue_eq_wordsV b]
    exact hobs
  exact ⟨.tuple [], heap, cs, hpobs, hrom, hbound, sel.children_le_two l n,
    a, b, heap, input, s, hobs, hok, hdec, hch⟩

/-- `AcceptedSound` with `MultiStarkAggrPcd.AggrWitnessedRelFor` on the entry-gated weak generic
system, dispatched through `EntryGatedWeak.parametric_entry_weak_acceptedSound_max_of_rel`. -/
theorem acceptedSound_aggrWitnessedRelFor_generic_weak {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    {source : Generic.Source Fp} {entry : String}
    (hsrc : preparedA.environment.source = source)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = entry)
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
    let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
      (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
    AcceptedSound R (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (AggrWitnessedRelFor preparedA claimArgsOf (GenericExecChildren source entry linkA.cert)
        kA kV) :=
  Ix.Cert.Aggr.EntryGatedWeak.parametric_entry_weak_acceptedSound_max_of_rel hdecV hchkV hsV
    (aggregateExecutionRelFor_generic_weak preparedA hsrc hfind hvA hvV hdecA hchkA hsA linkA
      unitA hEntry calls)

/-! ## Relativized-ROM 123-bit PCD corollary -/

/-- **Generic envelope-based aggregation 123-bit relativized-ROM PCD soundness** (free of
`ChildKnowledgeAfter`). Instantiates `RelativizedRom.twoKeyEntryWeak_relativized_pcd_bits_123`
with `genericWeakSelector` and `acceptedSound_generic_weak`, and simplifies
`pruneLeaves (IsVmNode kA kV) R.children` to `sel.children`. -/
theorem generic_aggr_relativized_pcd_bits_123
    {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idxA idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let sel := genericWeakSelector hvA hvV hdecA hchkA hsA linkA unitA hEntry
      ∀ (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak
          (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV sel.children calls
        Ix.Cert.Aggr.RelativizedRom.Relativized R →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n →
            Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
              idxV n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            GenericInnerWitnessed source entry kA kV idxA n (sel.children l' n)) →
          ¬ TreeFails sel.children n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ,
          LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' => rl.1.2 = true ∧
              (∃ G : DomainSep.KeyedInput → Digest,
                (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
              TreeFails sel.children (root rl.1.1) d rl.2)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    twoKeyEntryWeak_relativized_pcd_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hvb, vA, hvA, vV, hvV, ?_⟩
  intro sel calls R hRel TreeFails d hNotFails A adv Q hQ root W hW
  have hAcc := acceptedSound_generic_weak (idxV := idxV) hvA hvV hdecA hchkA hsA linkA unitA
    hEntry hdecV hchkV hsV calls
  have hprune : pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
    sel.pruneLeaves_children
  have hinst := hmain idxA sel.children calls hRel
    (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
    (GenericInnerWitnessed source entry kA kV idxA) hAcc TreeFails d
  change (∀ (l : Log ByteAns) (n₀ : ByteNode),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV
          n) →
      (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
        GenericInnerWitnessed source entry kA kV idxA n
          (pruneLeaves (IsVmNode kA kV) sel.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) sel.children l' n = []) →
      ¬ TreeFails (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l) → _ at hinst
  rw [hprune] at hinst
  have hres := hinst (fun l n₀ hv hl hi _ => hNotFails l n₀ hv hl hi) A adv Q hQ root W hW
  have hpruneR : pruneLeaves (IsVmNode kA kV)
      (Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV)
        kA kV proofMessagesBytes idxA hvA hvV sel.children calls).children = sel.children :=
    sel.pruneLeaves_children
  rw [hpruneR] at hres
  exact hres

/-! ## Strong-verifier twin via `observations_of_deployed` -/

/-- Strong-verifier twin of `acceptedSound_generic_weak` on `twoKeyEntryRecSystem`, built
directly from `CompiledIxVMAggrExecution.observations_of_deployed`. -/
theorem acceptedSound_generic_strong {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    ∃ (children : Log ByteAns → ByteNode → List ByteNode)
      (raw : Log ByteAns → ByteNode → Option AggrStepWitness),
      (∀ l m, children l m = match raw l m with | some s => slotNodes s | none => []) ∧
      (∀ l m, (raw l m).isSome = true ↔ VerifiedNode idxA l m hvA hvV) ∧
      (∀ l m, (children l m).length ≤ 2) ∧
      (∀ l m, ¬ IsAggrNode kA kV m → children l m = []) ∧
      (∀ l idxV' blob d root, checkObserved kA kV idxA idxV' blob (raw l) d root = true →
        let allow := ofUInt8List blob.data.toList
        let ad := allowedDigest allow
        ∃ od t, BoundClaim idxA root ad od ∧ verifyAggregateRoot ad od t = 1 ∧
          SubtreesAccepted ad t ∧ PcdAggrTreeLeavesInPcd8 kA kV idxV'
            (CompiledIxVMAggrChecks.children (select allow (raw l))) root d l ad t) ∧
      (∀ calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns,
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        AcceptedSound R (IsVmNode kA kV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
          (GenericInnerWitnessed source entry kA kV idxA)) := by
  classical
  let obs (l : Log ByteAns) :=
    observations_of_deployed (idx := idxA) hvA hvV hdecA hchkA hsA linkA unitA hEntry l
  let raw (l : Log ByteAns) := Classical.choose (obs l)
  have hobs (l : Log ByteAns) := Classical.choose_spec (obs l)
  let children (l : Log ByteAns) (m : ByteNode) :=
    match raw l m with | some s => slotNodes s | none => []
  have hle : ∀ l m, (children l m).length ≤ 2 := fun l m => by
    dsimp only [children]
    cases raw l m with
    | none => simp
    | some s => exact slotNodes_length_le_two s
  have hna : ∀ l m, ¬ IsAggrNode kA kV m → children l m = [] := fun l m h => by
    dsimp only [children]
    cases hr : raw l m with
    | none => rfl
    | some s =>
      exact (h (((hobs l).1 m).mp (by change (raw l m).isSome = true; rw [hr]; rfl)).aggr).elim
  refine ⟨children, raw, fun _ _ => rfl, fun l => (hobs l).1, hle, hna, fun l => (hobs l).2.2,
    fun calls => ?_⟩
  refine ⟨fun l n hAcc hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
    (vmChildStatement_of_accepted_good hdecV hchkV hsV
      (accepts_twoKeyEntry_iff.mp hAcc).1 hG hV d hcl),
    fun l n hAcc hG hnV => ?_⟩
  have hA := isAggrNode_of_accepts_of_not_isVmNode (accepts_twoKeyEntry_iff.mp hAcc).1 hnV
  have hver := verifiedNode_of_entry_accepted hA hAcc hG
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((hobs l).1 n |>.mpr hver)
  obtain ⟨ad, od, hexec, hwhole⟩ := (hobs l).2.1 n s hs
  have hch : children l n = slotNodes s := by
    change (match raw l n with | some s => slotNodes s | none => []) = slotNodes s
    rw [show raw l n = some s from hs]
  exact ⟨hA, ad, od, s, hexec, hch, hle l n, fun hw c hc => hwhole hw c (hch ▸ hc)⟩

/-! ## Negative controls -/

/-- Negative control: an IxVM leaf node cannot satisfy `GenericInnerWitnessed`. -/
theorem not_genericInnerWitnessed_of_isVmNode {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {idxA : Nat} {n : ByteNode} {children : List ByteNode}
    (hV : IsVmNode kA kV n) :
    ¬ GenericInnerWitnessed source entry kA kV idxA n children := fun h => by
  cases h.1.symm.trans hV

/-- Negative control: empty claims bytes cannot satisfy `GenericInnerWitnessed` (closing the
claims-replacement obstruction of the unbound witness relation). -/
theorem not_genericInnerWitnessed_of_empty_claims {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {idxA : Nat} {vk pb : ByteArray} {children : List ByteNode} :
    ¬ GenericInnerWitnessed source entry kA kV idxA (vk, ByteArray.empty, pb) children := by
  rintro ⟨_, _, _, _, ⟨_, _, _, _, ⟨_, hd, _⟩, _⟩, _⟩
  have hnone : Wire.decodeClaims ByteArray.empty = none := rfl
  cases hnone.symm.trans hd

/-- Negative control: `GenericInnerWitnessed` rejects any child list of length `> 2`. -/
theorem not_genericInnerWitnessed_of_length_gt_two {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {idxA : Nat} {n : ByteNode} {children : List ByteNode}
    (hgt : 2 < children.length) :
    ¬ GenericInnerWitnessed source entry kA kV idxA n children :=
  fun ⟨_, _, _, _, _, _, hle, _⟩ => Nat.not_le_of_gt hgt hle

/-- Negative control: shapes `10`, `11`, `12`, and `17` are excluded from `WholeBatch`. -/
theorem not_wholeBatch_of_excluded_shape (s : AggrStepWitness)
    (h : s.shape = 10 ∨ s.shape = 11 ∨ s.shape = 12 ∨ s.shape = 17) :
    ¬ WholeBatch s := by
  unfold WholeBatch
  omega

/-! ## Axiom locks -/

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.generic_child_weakAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generic_child_weakAccepted

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.generic_child_weakAccepted_of_sizeLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generic_child_weakAccepted_of_sizeLt

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.nonWholeBatch_shape_of_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonWholeBatch_shape_of_execution

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.acceptedSound_generic_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_generic_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.acceptedSound_generic_weak_compiledCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_generic_weak_compiledCap

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.aggregateExecutionRelFor_generic_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateExecutionRelFor_generic_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.acceptedSound_aggrWitnessedRelFor_generic_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_aggrWitnessedRelFor_generic_weak

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.generic_aggr_relativized_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generic_aggr_relativized_pcd_bits_123

/-- info: 'Refine.EndToEnd.AcceptedSoundGeneric.acceptedSound_generic_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedSound_generic_strong

end Refine.EndToEnd.AcceptedSoundGeneric
