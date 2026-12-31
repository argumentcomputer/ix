import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines

/-!
# Constructive, Bridge-Free Arbitrary `k`-Hop (`k = 4` & `MAX_AIUR_HOPS = 8`) `LeanTiling2V1` Multi-Hop Outer Compression → Compiled IxVM E2E (`Refine.EndToEnd.ConstructiveMultiHopE2E`)

Eliminates `OuterTiling2{Single,Mixed}MirrorBridge` across **arbitrary `k`-hop** (and concretely
instantiated at `4`-hop AND `maxAiurHops = 8`) `LeanTiling2V1` multi-hop outer compression
chains for `MultiStark.StarkShrinkNarrow.recursionProgram`, composing `OuterTiling2Sound`
claimed `ObsFn` + `FieldArgsBoundedOn (2 ^ 39)`, `StarkShrinkNarrowRefines` (refinement of
`Blake3Narrow` + `PcsMultiArity` + `StarkVerifierOuterHop` → `verifyMultiStarkProofPureF`), and
`OuterTiling2NarrowMirrorLenientHolds` (`outerTiling2{Single,Mixed}SourceObsHolds_to_narrow_lenient`)
over **ONE shared lazily sampled `ByteAns` random oracle** down to compiled `IxVM` leaves in
`VSet.{u}`:

1. **Section 1 — Hop Constants & Deterministic `k`-Hop `HopPin` Chain Soundness:**
   - `compactFourHops = 4` and `maxAiurHops = 8` (`MAX_AIUR_HOPS`);
   - `MultiHopNarrowMirrorHolds`: all `k` hops satisfy `OuterTiling2NarrowMirrorLenientHolds`;
   - `multiHopNarrowMirror_chain_lenient`, `multiHopNarrowMirror_chain_pinnedWeak_of_fuel64`, and
     `multiHopNarrowMirror_chain_innerRoot`: deterministic `k`-hop chaining proving that either
     **every** hop `i : Fin k` has concrete bytes `(kb_i, pb_i)` accepted by
     `verifyMultiStarkProofPureF` (or `Pinned.verifyBatchBytesPinnedWeak` at `fuel ≤ 64`) against
     its pinned `(vkDig i, cb i)`, or some hop `i : Fin k` exhibits a concrete 256-bit BLAKE3
     collision against `cb i`.

2. **Section 2 — Shared-Oracle `k`-Hop Joint Experiment, Commutation, & Arbitrary-`k` ROM Union Bound:**
   - `runFinComp`, `runFinComp_queryBound`, `runFinComp_queryCost`, `expect_runFinComp_extract`,
     and `prob_runFinComp_extract`: commutes any hop `j : Fin (m + 1)` cleanly to the front of `k`
     sequential `ByteAns` oracle computations via `Fin.succAbove` / `Fin.insertNth`;
   - `multiHopJointExp`, `multiHopOuterAdv`, `multiHopInnerAdv`, `prob_multiHopJoint_hop_le`,
     `prob_multiHopJoint_inner_le`, and `prob_multiHopJoint_union_le`: splits joint `k`-hop outer
     + inner two-key PCD failure over ONE shared `ByteAns` random oracle into the exact sum of
     all `k` per-hop byte-experiment errors plus the inner PCD error.

3. **Section 3 — Constructive Bridge-Free Per-Hop Narrow Packages (Transparent & Pinned-VK `--stark-zk`,
   Options B & C, plus Heterogeneous Chains):**
   - `NarrowSingleTransparentHop` (Option C `SingleCircuit`, transparent, unguarded),
   - `NarrowMixedStrictTransparentHop` (Option B `MixedCompact`, transparent, strict unguarded),
   - `NarrowSingleZkPinnedVkHop` (Option C `SingleCircuit`, pinned-VK `--stark-zk`, unguarded),
   - `NarrowMixedStrictZkPinnedVkHop` (Option B `MixedCompact`, pinned-VK `--stark-zk`, strict),
   - `ConstructiveNarrowHop` (unified 4-mode inductive supporting mixed transparent-intermediate +
     pinned-VK `--stark-zk` final-hop chains) with constructive soundness discharges.

4. **Section 4 — Arbitrary `k`-Hop, 4-Hop, and 8-Hop (`maxAiurHops = 8`) Bridge-Free 3-Stage E2E Headlines:**
   - Arbitrary `k`-hop (`k : ℕ`): transparent Option C, transparent Option B strict, pinned-VK ZK
     Option C, pinned-VK ZK Option B strict, and heterogeneous multi-mode chains (all achieving
     `123`-bit combined-work sum / `122`-bit max-work + `∑ κ` with ZERO `MirrorBridge` hypothesis);
   - Concrete `4`-hop (`compactFourHops = 4`) and `8`-hop (`maxAiurHops = 8`) specializations
     across all 5 families.

5. **Section 5 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
   Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `axiom`,
   zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.ConstructiveMultiHopE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer (RecursionEntryMirrorLenient knownClaims_of_lenient)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E

universe u

/-! ## Section 1: Hop Constants & Deterministic `k`-Hop Narrow-Mirror Chain Soundness -/

section DeterministicMultiHopChain

/-- Standard 4-hop compact `LeanTiling2V1` outer shrinker depth. -/
def compactFourHops : ℕ := 4

/-- Maximum supported Aiur STARK shrinker hop count (`MAX_AIUR_HOPS = 8` in
`crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def maxAiurHops : ℕ := 8

/-- **Multi-hop constructive narrow-mirror predicate:** every hop `i : Fin k` in a `k`-hop
`LeanTiling2V1` outer chain satisfies `OuterTiling2NarrowMirrorLenientHolds (bases i) (pres i)`
with ZERO external `MirrorBridge` hypothesis. -/
def MultiHopNarrowMirrorHolds {k : ℕ}
    (bases : Fin k → Tiling2ExportBase)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, OuterTiling2NarrowMirrorLenientHolds (bases i) (pres i)

/-- **Fuel-parameterized multi-hop constructive narrow-mirror predicate:** every hop `i : Fin k`
in a `k`-hop `LeanTiling2V1` outer chain satisfies
`OuterTiling2NarrowMirrorLenientFHolds (fuels i) (bases i) (pres i)` at its concrete accepting
execution's sampler fuel `fuels i`. -/
def MultiHopNarrowMirrorFHolds {k : ℕ}
    (fuels : Fin k → Nat)
    (bases : Fin k → Tiling2ExportBase)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, OuterTiling2NarrowMirrorLenientFHolds (fuels i) (bases i) (pres i)

/-- **Deterministic `k`-hop `HopPin` lenient mirror chain soundness:**
Given `MultiHopNarrowMirrorHolds bases pres`, a chain of pinned stage VK digests
`vkDig : Fin k → Digest8`, known stage claims `cb : Fin k → ByteArray` (`(cb i).size < 2 ^ 35`),
and per-hop `Tiling2RootSpec`s at `MultiStark::verify_multi_stark_proof` carrying
`[digestValue (vkDig i), digestValue (packDigest8V05 (blake3Pure (cb i)))]`:
- **Either** every hop `i : Fin k` has concrete system/proof bytes `(kb_i, pb_i)` accepted by
  `verifyMultiStarkProofPureF fuel_i sd_i cd_i kb_i (cb i) pb_i = 1` with `BLAKE3(kb_i) = vkDig i`,
- **Or** some hop `i : Fin k` exhibits a concrete 256-bit BLAKE3 collision against `cb i`! -/
theorem multiHopNarrowMirror_chain_lenient {k : ℕ}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : MultiHopNarrowMirrorHolds bases pres)
    (vkDig : Fin k → Digest8) (cb : Fin k → ByteArray)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digest8Value (vkDig i),
       IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root) :
    (∀ i : Fin k,
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i ∧
        digest8OfWords sd = vkDig i ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)) := by
  by_cases hCol : ∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases knownClaims_of_lenient
      (hChain i (vkDig i) (packDigest8V05 (_root_.AddressV05.blake3Pure (cb i))) (R i)
        (hRname i) (hRargs i) (hclaims i))
      (cb i) (hcbSize i) rfl with hAcc | ⟨cb', hne, hdig⟩
    · exact hAcc
    · exact absurd ⟨i, cb', hne, hdig⟩ hCol

/-- **Chained multi-hop mirror unchaining conclusion (`MultiHopChainedMirrorUnchained`):**
either every hop `i : Fin k` has concrete system/proof bytes `(kb_i, pb_i)` accepted by
`verifyMultiStarkProofPureF` against `(vkDig i, cb i)` with `BLAKE3(kb_i) = vkDig i`, or some hop
exhibits a concrete 256-bit BLAKE3 collision against `cb i`. -/
def MultiHopChainedMirrorUnchained {k : ℕ}
    (vkDig : Fin k → Digest8) (cb : Fin k → ByteArray) : Prop :=
  (∀ i : Fin k,
    ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i ∧
      digest8OfWords sd = vkDig i ∧
      digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
  (∃ (i : Fin k) (cb' : ByteArray),
    cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i))

/-- **Deterministic `k`-hop fuel-64 upgrade (non-vacuous accepting-run fuel bound, Finding 19 / 18B+18C fixed for all `k ≥ 1`):**
Given concrete per-hop execution fuels `fuels : Fin k → Nat` with `hfuel0 : ∀ i, i.val = 0 → fuels i ≤ 64`
(bounding ONLY the accepting run at hop `0`, avoiding the vacuous universal `∀ fuel, ... → fuel ≤ 64`
contradicted by `verifyMultiStarkProofPureF_mono`):
- Hop `i = 0` (the innermost `IXAGGR2` / `IxVM` binary segmented-ROM proof) upgrades to
  `Pinned.verifyBatchBytesPinnedWeak kb_0 (cb 0) pb_0 = true`;
- Every hop `i ≥ 1` (each intermediate `LeanTiling2V1` 1-shard pinned multi-arity hop with
  `stage1Pinning = true` and `pre ∈ {.balanced, .ultraZk}`, allowing unsegmented ROMs!) upgrades to
  `PinnedMultiArityOuterAccepted kb_i (cb i) pb_i` (CertiFRI's 1-shard pinned multi-arity verifier),
with `BLAKE3(kb_i) = vkDig i`, or exhibits a target-scoped 256-bit BLAKE3 collision against `cb i`! -/
theorem multiHopNarrowMirror_chain_pinnedWeak_of_fuel64 {k : ℕ}
    {fuels : Fin k → Nat}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : MultiHopNarrowMirrorFHolds fuels bases pres)
    (hfuel0 : ∀ i : Fin k, i.val = 0 → fuels i ≤ 64)
    (vkDig : Fin k → Digest8) (cb : Fin k → ByteArray)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digest8Value (vkDig i),
       IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root)
    (hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i →
      verifyMultiStarkProofPureF (fuels i) sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      if decide (i.val ≠ 0) then
        PinnedMultiArityOuterAccepted kb (cb i) pb
      else
        VerifierEntries.streamsFit
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = true ∧
        WireBridge.claimsAtMostOneOk
          (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
          (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧
        ∃ key : Key, decodeKey kb = some key ∧ Pinned.keyOk key = true ∧
          Pinned.keyHasUnsegmentedRom key = false ∧
          WireBridge.keyRowWeightsMirrorOk key = true ∧
          FixedTables.programKeyBoundsOk kb = true) :
    (∀ i : Fin k, ∃ (kb pb : ByteArray),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i ∧
      NarrowHopVerifierAccepted (decide (i.val ≠ 0)) kb (cb i) pb) ∨
    (∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)) := by
  by_cases hCol : ∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64
      (hChain i) (R i) (hRname i) (hRargs i) (hclaims i)
      (cb i) (hcbSize i) rfl (isOuterHop := decide (i.val ≠ 0))
      (fun hFalse => hfuel0 i (by simpa using hFalse)) (hClose i) with hAcc | ⟨cb', hne, hdig⟩
    · exact hAcc
    · exact absurd ⟨i, cb', hne, hdig⟩ hCol

/-- **Inner-root extraction from any non-empty (`k ≥ 1`) multi-hop chain:** extracts the
innermost hop (`0 : Fin k`) connecting the `k`-hop outer chain directly to the inner `IXAGGR2`
root `(vkDig 0, cb 0)`. -/
theorem multiHopNarrowMirror_chain_innerRoot {k : ℕ} (hk : 0 < k)
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : MultiHopNarrowMirrorHolds bases pres)
    {a b : Digest8} (R₀ : Tiling2RootSpec (bases ⟨0, hk⟩))
    (hRname : R₀.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : R₀.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b])
    (hclaims : batchClaimsFp (pres ⟨0, hk⟩) =
      requestClaimRows (bases ⟨0, hk⟩).S (bases ⟨0, hk⟩).idOf R₀.root) :
    RecursionEntryMirrorLenient a b :=
  hChain ⟨0, hk⟩ a b R₀ hRname hRargs hclaims

end DeterministicMultiHopChain

/-! ## Section 2: Shared-Oracle `k`-Hop Joint Experiment, Commutation, & Arbitrary-`k` ROM Union Bound -/

section SharedOracleMultiHop

/-- Sequentially run `k` independent `ByteAns` oracle computations of type `α`, returning their
output vector `Fin k → α`. -/
def runFinComp : ∀ {k : ℕ} {α : Type},
    (Fin k → OracleComp ByteAns α) → OracleComp ByteAns (Fin k → α)
  | 0, _, _ => .pure Fin.elim0
  | _ + 1, _, cs =>
    (cs 0).bind fun x0 =>
      (runFinComp (fun j => cs j.succ)).bind fun xs =>
        .pure (Fin.cons x0 xs)

theorem runFinComp_queryBound : ∀ {k : ℕ} {α : Type}
    {cs : Fin k → OracleComp ByteAns α} {B : Fin k → ℕ},
    (∀ i : Fin k, (cs i).QueryBound (B i)) →
    (runFinComp cs).QueryBound (∑ i : Fin k, B i)
  | 0, _, _, _, _ => by
    simp only [runFinComp, Finset.univ_eq_empty, Finset.sum_empty]
    exact queryBound_pure _ 0
  | _ + 1, _, cs, B, hB => by
    unfold runFinComp
    rw [Fin.sum_univ_succ]
    refine ((hB 0).bind fun _ =>
      ((runFinComp_queryBound (fun j => hB j.succ)).bind fun _ =>
        queryBound_pure _ 0)).mono ?_
    omega

theorem runFinComp_queryCost {cost : DomainSep.KeyedInput → ℕ} : ∀ {k : ℕ} {α : Type}
    {cs : Fin k → OracleComp ByteAns α} {W : Fin k → ℕ},
    (∀ i : Fin k, (cs i).QueryCost cost (W i)) →
    (runFinComp cs).QueryCost cost (∑ i : Fin k, W i)
  | 0, _, _, _, _ => by
    simp only [runFinComp, Finset.univ_eq_empty, Finset.sum_empty]
    exact queryCost_pure _ 0
  | _ + 1, _, cs, W, hW => by
    unfold runFinComp
    rw [Fin.sum_univ_succ]
    refine ((hW 0).bind fun _ =>
      ((runFinComp_queryCost (fun j => hW j.succ)).bind fun _ =>
        queryCost_pure _ 0)).mono ?_
    omega

private theorem expect_zero_eq_zero {α : Type*} (c : OracleComp ByteAns α) (l : Log ByteAns) :
    expect (fun _ _ => (0 : ℝ)) c l = 0 := by
  induction c generalizing l with
  | pure _ => rfl
  | queryBind x k ih =>
    cases hx : l.dlookup x with
    | some y =>
      rw [expect_queryBind_of_lookup hx]
      exact ih y l
    | none =>
      rw [expect_queryBind_of_fresh hx]
      simp only [ih, Finset.sum_const_zero, zero_div]

private theorem prob_false_eq_zero {α : Type*} (c : OracleComp ByteAns α) (l : Log ByteAns) :
    prob (fun _ _ => False) c l = 0 := by
  unfold prob
  convert expect_zero_eq_zero c l using 2
  funext _ _
  split_ifs with h
  · exact False.elim h
  · rfl

/-- Finite union bound for an existential event over `Fin k`. -/
theorem prob_exists_fin_le_sum {α : Type*} : ∀ {k : ℕ}
    (E : Fin k → α → Log ByteAns → Prop) (c : OracleComp ByteAns α) (l : Log ByteAns),
    prob (fun a l' => ∃ j : Fin k, E j a l') c l ≤ ∑ j : Fin k, prob (E j) c l
  | 0, E, c, l => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hEq : (fun a l' => ∃ j : Fin 0, E j a l') = (fun _ _ => False) := by
      funext a l'; exact propext ⟨fun ⟨j, _⟩ => Fin.elim0 j, False.elim⟩
    rw [hEq, prob_false_eq_zero]
  | _ + 1, E, c, l => by
    rw [Fin.sum_univ_succ]
    have hSplit :
        prob (fun a l' => ∃ j : Fin (_ + 1), E j a l') c l ≤
          prob (E 0) c l + prob (fun a l' => ∃ j : Fin _, E j.succ a l') c l := by
      refine prob_le_add_of_outcome fun a l' _ ⟨j, hj⟩ => ?_
      revert hj
      exact Fin.cases (fun h0 => Or.inl h0) (fun j' hj' => Or.inr ⟨j', hj'⟩) j
    exact hSplit.trans (add_le_add le_rfl (prob_exists_fin_le_sum (fun j => E j.succ) c l))

/-- **Commutation extraction for `runFinComp` (expectation form):**
For any `ExpectLookupInvariant` integrand `f` and any index `j : Fin (m + 1)`, running
`runFinComp cs` followed by `k` has the exact same expectation as running `cs j` FIRST, then the
remaining `m` computations `fun i => cs (j.succAbove i)`, and reassembling via `Fin.insertNth j`. -/
theorem expect_runFinComp_extract : ∀ {m : ℕ} {α : Type} {γ : Type*}
    (cs : Fin (m + 1) → OracleComp ByteAns α)
    (j : Fin (m + 1))
    (k : (Fin (m + 1) → α) → OracleComp ByteAns γ)
    {f : γ → Log ByteAns → ℝ}, ExpectLookupInvariant f → ∀ (l : Log ByteAns),
    expect f ((runFinComp cs).bind k) l =
      expect f ((cs j).bind fun xj =>
        (runFinComp (fun i : Fin m => cs (j.succAbove i))).bind fun xs =>
          k (Fin.insertNth j xj xs)) l
  | 0, α, γ, cs, j, k, f, _, l => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [runFinComp, OracleComp.bind_assoc, OracleComp.pure_bind]
    have hEq : ∀ x0 : α,
        Fin.cons (α := fun _ => α) x0 Fin.elim0 =
          Fin.insertNth (α := fun _ => α) (0 : Fin 1) x0 Fin.elim0 := by
      intro x0
      funext r
      have hr : r = 0 := Fin.eq_zero r
      subst hr
      simp [Fin.insertNth_apply_same]
    simp only [hEq]
  | m' + 1, α, γ, cs, j, k, f, hf, l => by
    refine Fin.cases ?_ ?_ j
    · simp only [runFinComp, OracleComp.bind_assoc, OracleComp.pure_bind]
      have hsa : ∀ r' : Fin (m' + 1), (0 : Fin (m' + 2)).succAbove r' = r'.succ := by
        intro r'
        apply Fin.ext
        simp only [Fin.succAbove]
        split_ifs with h
        · exact absurd h (by change ¬ (r'.val < 0); omega)
        · rfl
      have hEq : ∀ (x0 : α) (xs : Fin (m' + 1) → α),
          Fin.cons (α := fun _ => α) x0 xs =
            Fin.insertNth (α := fun _ => α) (0 : Fin (m' + 2)) x0 xs := by
        intro x0 xs
        funext r
        refine Fin.succAboveCases (0 : Fin (m' + 2)) ?_ ?_ r
        · simp [Fin.insertNth_apply_same]
        · intro r'
          rw [Fin.insertNth_apply_succAbove, hsa]
          rfl
      simp only [hEq, hsa]
    · intro j'
      have hUnfold :
          (runFinComp cs).bind k =
            (cs 0).bind fun x0 =>
              (runFinComp (fun i : Fin (m' + 1) => cs i.succ)).bind fun xs =>
                k (Fin.cons x0 xs) := by
        simp only [runFinComp, OracleComp.bind_assoc, OracleComp.pure_bind]
      rw [hUnfold]
      have hStep1 :
          expect f ((cs 0).bind fun x0 =>
              (runFinComp (fun i : Fin (m' + 1) => cs i.succ)).bind fun xs =>
                k (Fin.cons x0 xs)) l =
          expect f ((cs 0).bind fun x0 =>
              (cs j'.succ).bind fun xj =>
                (runFinComp (fun i : Fin m' => cs (j'.succAbove i).succ)).bind fun xs =>
                  k (Fin.cons x0 (Fin.insertNth (α := fun _ => α) j' xj xs))) l := by
        rw [expect_bind, expect_bind]
        refine expect_congr_of_outcome fun x0 l' _ => ?_
        exact expect_runFinComp_extract (fun i : Fin (m' + 1) => cs i.succ) j'
          (fun xs => k (Fin.cons x0 xs)) hf l'
      rw [hStep1]
      rw [expect_bind_comm hf (cs 0) (cs j'.succ)]
      have hStep2 :
          (fun xj =>
            (cs 0).bind fun x0 =>
              (runFinComp (fun i : Fin m' => cs (j'.succAbove i).succ)).bind fun xs =>
                k (Fin.cons x0 (Fin.insertNth (α := fun _ => α) j' xj xs))) =
          (fun xj =>
            (runFinComp (fun i : Fin (m' + 1) => cs (j'.succ.succAbove i))).bind fun xs =>
              k (Fin.insertNth (α := fun _ => α) j'.succ xj xs)) := by
        funext xj
        simp only [runFinComp, OracleComp.bind_assoc, OracleComp.pure_bind]
        have h0 : j'.succ.succAbove 0 = 0 := by
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs with h
          · rfl
          · exact absurd (by change 0 < j'.val + 1; omega) h
        have hSucc : ∀ i : Fin m', j'.succ.succAbove i.succ = (j'.succAbove i).succ := by
          intro i
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (Nat.lt_of_succ_lt_succ (show i.val + 1 < j'.val + 1 from h1)) h2
          · exact absurd (Nat.succ_lt_succ (show i.val < j'.val from h2)) h1
          · rfl
        have hCons : ∀ (x0 : α) (xs : Fin m' → α),
            Fin.cons (α := fun _ => α) x0 (Fin.insertNth (α := fun _ => α) j' xj xs) =
              Fin.insertNth (α := fun _ => α) j'.succ xj (Fin.cons (α := fun _ => α) x0 xs) := by
          intro x0 xs
          funext r
          refine Fin.succAboveCases j'.succ ?_ ?_ r
          · simp [Fin.insertNth_apply_same]
          · intro i
            rw [Fin.insertNth_apply_succAbove]
            refine Fin.cases ?_ ?_ i
            · rw [h0]; rfl
            · intro i'
              rw [hSucc]
              simp [Fin.insertNth_apply_succAbove]
        simp only [h0, hSucc, hCons]
      rw [hStep2]

/-- **Commutation extraction for `runFinComp` (probability form).** -/
theorem prob_runFinComp_extract {m : ℕ} {α : Type} {γ : Type*}
    (cs : Fin (m + 1) → OracleComp ByteAns α)
    (j : Fin (m + 1))
    (k : (Fin (m + 1) → α) → OracleComp ByteAns γ)
    {E : γ → Log ByteAns → Prop} (hE : DLookupInvariant E) (l : Log ByteAns) :
    prob E ((runFinComp cs).bind k) l =
      prob E ((cs j).bind fun xj =>
        (runFinComp (fun i : Fin m => cs (j.succAbove i))).bind fun xs =>
          k (Fin.insertNth j xj xs)) l :=
  expect_runFinComp_extract cs j k (expectLookupInvariant_of_dlookupInvariant hE) l

/-- **Per-hop reduction adversary (`multiHopOuterAdv j`):** given hop `j`'s verifying key `vkj`,
runs the inner setup `setupAV`, the remaining `m` outer setups (`i ≠ j`), and `adv` on the full
`m + 1` outer VK tuple (with `vkj` inserted at index `j`). -/
def multiHopOuterAdv {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A) :
    ByteArray → OracleComp ByteAns (KAV × A) := fun vkj =>
  setupAV.bind fun kAV =>
    (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
      (adv (kAV, Fin.insertNth j vkj (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)))).bind
        fun a => .pure (kAV, a)

theorem multiHopOuterAdv_queryBound {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryBound
      (NSAV + (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) + Q) := by
  unfold multiHopOuterAdv
  have hRest := runFinComp_queryBound (fun i : Fin m => (specs (j.succAbove i)).setupO_queryBound)
  refine (hSAV.bind fun kAV =>
    hRest.bind fun ksRest =>
      (hQ _).bind fun _ => queryBound_pure _ 0).mono ?_
  omega

theorem multiHopOuterAdv_queryCost_v6Single {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryCost (transcriptLoad .v6Single 2)
      ((NSAV + ∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) * 2 + WO) := by
  unfold multiHopOuterAdv
  have hwt : ∀ x, transcriptLoad .v6Single 2 x ≤ 2 := fun x => transcriptLoad_le .v6Single 2 x
  have hRest := (runFinComp_queryBound (fun i : Fin m =>
    (specs (j.succAbove i)).setupO_queryBound)).queryCost hwt
  refine ((hSAV.queryCost hwt).bind fun kAV =>
    hRest.bind fun ksRest =>
      (hWO _).bind fun _ => queryCost_pure _ 0).mono ?_
  omega

theorem multiHopOuterAdv_queryCost_narrowOuterHopLoad {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost narrowOuterHopLoad WO) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryCost narrowOuterHopLoad
      ((NSAV + ∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) * 2 + WO) := by
  unfold multiHopOuterAdv
  have hwt : ∀ x, narrowOuterHopLoad x ≤ 2 := narrowOuterHopLoad_le
  have hRest := (runFinComp_queryBound (fun i : Fin m =>
    (specs (j.succAbove i)).setupO_queryBound)).queryCost hwt
  refine ((hSAV.queryCost hwt).bind fun kAV =>
    hRest.bind fun ksRest =>
      (hWO _).bind fun _ => queryCost_pure _ 0).mono ?_
  omega

/-- **Inner reduction adversary (`multiHopInnerAdv`):** samples all `k` outer setups, runs `adv` on
the inner keys + all `k` outer VKs, and runs all `k` outer verifiers on the shared `ByteAns`
random oracle. -/
def multiHopInnerAdv {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) :
    KAV → OracleComp ByteAns (((Fin k → Digest) × A) × (Fin k → Bool)) := fun kAV =>
  (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
    (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
      (runFinComp (fun i =>
          (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind fun oks =>
        .pure ((ks, a), oks)

theorem multiHopInnerAdv_queryBound {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    {adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) (kAV : KAV) :
    (multiHopInnerAdv specs adv hopOut kAV).QueryBound
      ((∑ i : Fin k, (specs i).queryBoundSetupO) + Q +
        (∑ i : Fin k, (specs i).queryBoundVerifyO)) := by
  unfold multiHopInnerAdv
  have hS := runFinComp_queryBound (fun i => (specs i).setupO_queryBound)
  have hV : ∀ (ks : Fin k → Digest) (a : A),
      (runFinComp (fun i =>
        (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).QueryBound
        (∑ i : Fin k, (specs i).queryBoundVerifyO) :=
    fun ks a => runFinComp_queryBound (fun i => (specs i).verifyO_queryBound _)
  refine (hS.bind fun ks =>
    (hQ _).bind fun a =>
      (hV ks a).bind fun _ => queryBound_pure _ 0).mono ?_
  omega

theorem multiHopInnerAdv_loadBounded {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (PA PV : Profile) {adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A} {WI : Bool → ℕ}
    (hWI : ∀ b p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b))
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (rootI : KAV × (((Fin k → Digest) × A) × (Fin k → Bool)) → ByteNode) :
    LoadBounded (twoKeyLoad PA PV)
      (fun b =>
        (∑ i : Fin k, (specs i).queryBoundSetupO) * ((bif b then PA else PV).bounds.shards + 1) +
        WI b +
        (∑ i : Fin k, (specs i).queryBoundVerifyO) * ((bif b then PA else PV).bounds.shards + 1))
      (((Fin k → Digest) × A) × (Fin k → Bool))
      (multiHopInnerAdv specs adv hopOut) rootI := by
  intro b kAV
  unfold multiHopInnerAdv
  let B := (bif b then PA else PV).bounds.shards + 1
  have hwt : ∀ x, twoKeyLoad PA PV b x ≤ B := fun x => transcriptLoad_le .v6Batch _ x
  have hS := (runFinComp_queryBound (fun i => (specs i).setupO_queryBound)).queryCost hwt
  have hV : ∀ (ks : Fin k → Digest) (a : A),
      (runFinComp (fun i =>
        (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).QueryCost
        (twoKeyLoad PA PV b) ((∑ i : Fin k, (specs i).queryBoundVerifyO) * B) :=
    fun ks a => (runFinComp_queryBound (fun i => (specs i).verifyO_queryBound _)).queryCost hwt
  refine (hS.bind fun ks =>
    (hWI b _).bind fun a =>
      (hV ks a).bind fun _ => queryCost_pure _ 0).mono ?_
  dsimp only [B]
  omega

/-- **Shared-oracle `k`-hop + inner-PCD joint experiment (`multiHopJointExp`):**
Samples inner two-key setup `setupAV` and all `k` outer hop setups `specs i`, runs `adv` against
the inner keys and all `k` outer verifying keys, runs all `k` outer byte verifiers AND the inner
two-key recursive verifier `V_I.verifyM` on ONE common lazily sampled `ByteAns` random oracle. -/
def multiHopJointExp {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin k → Digest) × A) × (Fin k → Bool)) → Node) :
    OracleComp ByteAns ((KAV × (((Fin k → Digest) × A) × (Fin k → Bool))) × Bool) :=
  setupAV.bind fun kAV =>
    (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
      (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
        (runFinComp (fun i =>
            (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind fun oks =>
          (V_I.verifyM (rootI (kAV, ((ks, a), oks)))).bind fun okI =>
            .pure ((kAV, ((ks, a), oks)), okI)

theorem multiHopJointExp_eq_innerExperiment {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin k → Digest) × A) × (Fin k → Bool)) → Node) :
    multiHopJointExp setupAV specs adv hopOut V_I rootI =
      Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (multiHopInnerAdv specs adv hopOut)) rootI := by
  unfold multiHopJointExp Ix.Cert.Aggr.Recursion.experiment afterSetup multiHopInnerAdv
  simp only [bind_assoc, pure_bind]

private def multiHopMidStage {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × (((Fin k → Digest) × A) × (Fin k → Bool))) :=
  setupAV.bind fun kAV =>
    (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
      (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
        (runFinComp (fun i =>
            (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind fun oks =>
          .pure (kAV, ((ks, a), oks))

private theorem fin_insertNth_vkBytes {m : ℕ} {AttO : Fin (m + 1) → Type}
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (j : Fin (m + 1)) (kj : Digest) (ksRest : Fin m → Digest) :
    (fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r)) =
      Fin.insertNth (α := fun _ => ByteArray) j ((specs j).vkBytesO kj)
        (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)) := by
  funext r
  refine Fin.succAboveCases j ?_ ?_ r
  · simp [Fin.insertNth_apply_same]
  · intro i; simp [Fin.insertNth_apply_succAbove]

/-- **Per-hop marginal reduction (`prob_multiHopJoint_hop_le`):**
For any hop `j : Fin (m + 1)`, drops `V_I.verifyM`, commutes verifier `j` to the front of the
`m + 1` outer verifiers and drops the remaining `m` verifiers, commutes setup `j` past both the
other `m` outer setups and `setupAV`, yielding the exact single-hop `byteExperiment` of `specs j`
against `multiHopOuterAdv j`! -/
theorem prob_multiHopJoint_hop_le {m : ℕ} {KAV A Node : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → Node) :
    prob (fun out l =>
        (specs j).OuterAccepts (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
        ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)))
      (multiHopJointExp setupAV specs adv hopOut V_I rootI) [] ≤
    prob (fun out l =>
        (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
        ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
      (byteExperiment (specs j).verifyO
        ((specs j).setupO.bind fun kj =>
          (multiHopOuterAdv j setupAV specs adv ((specs j).vkBytesO kj)).bind fun ka =>
            .pure (kj, ka))
        (fun p => (specs j).attemptO p.1 (hopOut j p.2))) [] := by
  -- 1. Drop `V_I.verifyM`
  have hSplit :
      multiHopJointExp setupAV specs adv hopOut V_I rootI =
        (multiHopMidStage setupAV specs adv hopOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI) := by
    unfold multiHopJointExp multiHopMidStage
    simp only [bind_assoc, pure_bind]
  rw [hSplit]
  have hDropI :
      prob (fun out l =>
          (specs j).OuterAccepts (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
          ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)))
        ((multiHopMidStage setupAV specs adv hopOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI)) [] ≤
      prob (fun q l =>
          (specs j).OuterAccepts (q.2.1.1 j) (hopOut j (q.1, q.2.1.2)) l ∧
          ¬ (specs j).OuterStmt (q.2.1.1 j) (hopOut j (q.1, q.2.1.2)))
        (multiHopMidStage setupAV specs adv hopOut) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨okI, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨(specs j).outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDropI.trans ?_
  -- 2. Commute verifier `j` to front of the `m + 1` verifiers, then drop the other `m` verifiers
  let E_mid : (KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))) → Log ByteAns → Prop :=
    fun q l =>
      (specs j).OuterAccepts (q.2.1.1 j) (hopOut j (q.1, q.2.1.2)) l ∧
      ¬ (specs j).OuterStmt (q.2.1.1 j) (hopOut j (q.1, q.2.1.2))
  have hInvMid : DLookupInvariant E_mid := fun q l₁ l₂ hl =>
    and_congr ((specs j).outerAccepts_dlookup (q.2.1.1 j) (hopOut j (q.1, q.2.1.2)) () l₁ l₂ hl)
      Iff.rfl
  let midJ : OracleComp ByteAns (KAV × ((Fin (m + 1) → Digest) × A)) :=
    setupAV.bind fun kAV =>
      (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
        (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun _ =>
            .pure (kAV, (ks, a))
  have hCommV :
      prob E_mid (multiHopMidStage setupAV specs adv hopOut) [] =
      prob E_mid
        (setupAV.bind fun kAV =>
          (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
            (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                (runFinComp (fun i : Fin m =>
                  (specs (j.succAbove i)).verifyO
                    ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                      (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                  .pure (kAV, ((ks, a), Fin.insertNth j okj oksRest))) [] := by
    unfold multiHopMidStage
    rw [prob, expect_bind, prob, expect_bind]
    refine expect_congr_of_outcome fun kAV l₁ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun ks l₂ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun a l₃ _ => ?_
    exact expect_runFinComp_extract
      (fun i => (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))
      j (fun oks => .pure (kAV, ((ks, a), oks)))
      (expectLookupInvariant_of_dlookupInvariant hInvMid) l₃
  rw [hCommV]
  have hDropOtherV :
      prob E_mid
        (setupAV.bind fun kAV =>
          (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
            (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                (runFinComp (fun i : Fin m =>
                  (specs (j.succAbove i)).verifyO
                    ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                      (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                  .pure (kAV, ((ks, a), Fin.insertNth j okj oksRest))) [] ≤
      prob (fun r l =>
          (specs j).OuterAccepts (r.2.1 j) (hopOut j (r.1, r.2.2)) l ∧
          ¬ (specs j).OuterStmt (r.2.1 j) (hopOut j (r.1, r.2.2))) midJ [] := by
    have hFac :
        (setupAV.bind fun kAV =>
          (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
            (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                (runFinComp (fun i : Fin m =>
                  (specs (j.succAbove i)).verifyO
                    ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                      (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                  .pure (kAV, ((ks, a), Fin.insertNth (α := fun _ => Bool) j okj oksRest))) =
        (setupAV.bind fun kAV =>
          (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
            (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                .pure ((kAV, (ks, a)), okj)).bind fun r =>
          (runFinComp (fun i : Fin m =>
            (specs (j.succAbove i)).verifyO
              ((specs (j.succAbove i)).attemptO (r.1.2.1 (j.succAbove i))
                (hopOut (j.succAbove i) (r.1.1, r.1.2.2))))).bind fun oksRest =>
            .pure (r.1.1, ((r.1.2.1, r.1.2.2), Fin.insertNth (α := fun _ => Bool) j r.2 oksRest)) := by
      simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hFac]
    have hDrop :
        prob E_mid
          ((setupAV.bind fun kAV =>
            (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
              (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
                ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                  .pure ((kAV, (ks, a)), okj)).bind fun r =>
            (runFinComp (fun i : Fin m =>
              (specs (j.succAbove i)).verifyO
                ((specs (j.succAbove i)).attemptO (r.1.2.1 (j.succAbove i))
                  (hopOut (j.succAbove i) (r.1.1, r.1.2.2))))).bind fun oksRest =>
              .pure (r.1.1, ((r.1.2.1, r.1.2.2), Fin.insertNth (α := fun _ => Bool) j r.2 oksRest))) [] ≤
        prob (fun (r : (KAV × ((Fin (m + 1) → Digest) × A)) × Bool) l =>
            (specs j).OuterAccepts (r.1.2.1 j) (hopOut j (r.1.1, r.1.2.2)) l ∧
            ¬ (specs j).OuterStmt (r.1.2.1 j) (hopOut j (r.1.1, r.1.2.2)))
          (setupAV.bind fun kAV =>
            (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
              (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
                ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                  .pure ((kAV, (ks, a)), okj)) [] := by
      refine prob_bind_le_prob fun r l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
      obtain ⟨oksRest, l₁, hV', hP⟩ := outcome_bind.mp hV
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
      exact ⟨(specs j).outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
    refine hDrop.trans_eq ?_
    have hStrip :
        midJ = (setupAV.bind fun kAV =>
          (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
            (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                .pure ((kAV, (ks, a)), okj)).bind fun r => .pure r.1 := by
      simp only [midJ, OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hStrip, prob_bind_pure]
  refine hDropOtherV.trans_eq ?_
  -- 3. Commute setup `j` to front of `runFinComp`, then commute past `setupAV`, then repack!
  let E_j : (KAV × ((Fin (m + 1) → Digest) × A)) → Log ByteAns → Prop := fun r l =>
    (specs j).OuterAccepts (r.2.1 j) (hopOut j (r.1, r.2.2)) l ∧
    ¬ (specs j).OuterStmt (r.2.1 j) (hopOut j (r.1, r.2.2))
  have hInvJ : DLookupInvariant E_j := fun r l₁ l₂ hl =>
    and_congr ((specs j).outerAccepts_dlookup (r.2.1 j) (hopOut j (r.1, r.2.2)) () l₁ l₂ hl)
      Iff.rfl
  have hCommS :
      prob E_j midJ [] =
      prob E_j
        (setupAV.bind fun kAV =>
          (specs j).setupO.bind fun kj =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv (kAV, fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                ((specs j).verifyO
                  ((specs j).attemptO (Fin.insertNth (α := fun _ => Digest) j kj ksRest j) (hopOut j (kAV, a)))).bind
                  fun _ => .pure (kAV, (Fin.insertNth (α := fun _ => Digest) j kj ksRest, a))) [] := by
    unfold midJ
    rw [prob, expect_bind, prob, expect_bind]
    refine expect_congr_of_outcome fun kAV l₁ _ => ?_
    exact expect_runFinComp_extract (fun i => (specs i).setupO) j
      (fun ks =>
        (adv (kAV, fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun _ =>
            .pure (kAV, (ks, a)))
      (expectLookupInvariant_of_dlookupInvariant hInvJ) l₁
  rw [hCommS, prob_bind_comm hInvJ setupAV (specs j).setupO]
  let E_b : ((Digest × (KAV × A)) × Bool) → Log ByteAns → Prop := fun out l =>
    (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
    ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2)
  have hFinal :
      prob E_j
        ((specs j).setupO.bind fun kj =>
          setupAV.bind fun kAV =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv (kAV, fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                ((specs j).verifyO
                  ((specs j).attemptO (Fin.insertNth (α := fun _ => Digest) j kj ksRest j) (hopOut j (kAV, a)))).bind
                  fun _ => .pure (kAV, (Fin.insertNth (α := fun _ => Digest) j kj ksRest, a))) [] =
      prob E_b
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV specs adv ((specs j).vkBytesO kj)).bind fun ka =>
              .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j p.2))) [] := by
    have hExp :
        byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV specs adv ((specs j).vkBytesO kj)).bind fun ka =>
              .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j p.2)) =
        ((specs j).setupO.bind fun kj =>
          setupAV.bind fun kAV =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv (kAV, fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                ((specs j).verifyO
                  ((specs j).attemptO (Fin.insertNth (α := fun _ => Digest) j kj ksRest j) (hopOut j (kAV, a)))).bind
                  fun okj => .pure ((kAV, (Fin.insertNth (α := fun _ => Digest) j kj ksRest, a)), okj)).bind fun q =>
          .pure ((q.1.2.1 j, (q.1.1, q.1.2.2)), q.2) := by
      unfold byteExperiment multiHopOuterAdv
      simp only [OracleComp.bind_assoc, OracleComp.pure_bind, Fin.insertNth_apply_same,
        fin_insertNth_vkBytes]
    rw [hExp, prob_bind_pure]
    have hStripOk :
        ((specs j).setupO.bind fun kj =>
          setupAV.bind fun kAV =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv (kAV, fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                ((specs j).verifyO
                  ((specs j).attemptO (Fin.insertNth (α := fun _ => Digest) j kj ksRest j) (hopOut j (kAV, a)))).bind
                  fun _ => .pure (kAV, (Fin.insertNth (α := fun _ => Digest) j kj ksRest, a))) =
        ((specs j).setupO.bind fun kj =>
          setupAV.bind fun kAV =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv (kAV, fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                ((specs j).verifyO
                  ((specs j).attemptO (Fin.insertNth (α := fun _ => Digest) j kj ksRest j) (hopOut j (kAV, a)))).bind
                  fun okj => .pure ((kAV, (Fin.insertNth (α := fun _ => Digest) j kj ksRest, a)), okj)).bind fun q =>
          .pure q.1 := by
      simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hStripOk, prob_bind_pure]
  exact hFinal

theorem prob_multiHopJoint_inner_le {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin k → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin k → Digest) × A) × (Fin k → Bool)) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        (∀ i : Fin k, (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧ InnerBad (rootI out.1) l)
      (multiHopJointExp setupAV specs adv hopOut V_I rootI) [] ≤
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (multiHopInnerAdv specs adv hopOut)) rootI) [] := by
  rw [multiHopJointExp_eq_innerExperiment]
  exact prob_mono (fun _ _ ⟨_, hacc, hBad⟩ => ⟨hacc, hBad⟩) _ _

/-- **Unified Arbitrary `k`-Hop + Inner-PCD ROM Union Bound (`prob_multiHopJoint_union_le`):**
Splits joint bad acceptance across an arbitrary `(m + 1)`-hop outer compression chain and the inner
two-key PCD tree on ONE shared `ByteAns` random oracle into the exact sum of all `m + 1` per-hop
byte-experiment errors plus the inner PCD error! -/
theorem prob_multiHopJoint_union_le {m : ℕ} {KAV A Node : Type} {AttO : Fin (m + 1) → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        (∀ i : Fin (m + 1),
          (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        ((∃ j : Fin (m + 1),
            ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
          InnerBad (rootI out.1) l))
      (multiHopJointExp setupAV specs adv hopOut V_I rootI) [] ≤
    (∑ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV specs adv ((specs j).vkBytesO kj)).bind fun ka =>
              .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j p.2))) []) +
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (multiHopInnerAdv specs adv hopOut)) rootI) [] := by
  have hSplit := prob_le_add_of_outcome
    (E := fun out l =>
      (∀ i : Fin (m + 1),
        (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
      out.2 = true ∧
      ((∃ j : Fin (m + 1),
          ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
        InnerBad (rootI out.1) l))
    (E₁ := fun out l =>
      ∃ j : Fin (m + 1),
        (specs j).OuterAccepts (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
        ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)))
    (E₂ := fun out l =>
      (∀ i : Fin (m + 1),
        (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
      out.2 = true ∧ InnerBad (rootI out.1) l)
    (c := multiHopJointExp setupAV specs adv hopOut V_I rootI) (l := [])
    (fun _ _ _ ⟨hAcc, hOkI, hOr⟩ =>
      hOr.elim (fun ⟨j, hNot⟩ => Or.inl ⟨j, hAcc j, hNot⟩) (fun hBad => Or.inr ⟨hAcc, hOkI, hBad⟩))
  have hOuterSum :
      prob (fun out l =>
          ∃ j : Fin (m + 1),
            (specs j).OuterAccepts (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
            ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2)))
        (multiHopJointExp setupAV specs adv hopOut V_I rootI) [] ≤
      ∑ j : Fin (m + 1),
        prob (fun out l =>
            (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (specs j).verifyO
            ((specs j).setupO.bind fun kj =>
              (multiHopOuterAdv j setupAV specs adv ((specs j).vkBytesO kj)).bind fun ka =>
                .pure (kj, ka))
            (fun p => (specs j).attemptO p.1 (hopOut j p.2))) [] := by
    refine (prob_exists_fin_le_sum _ _ _).trans ?_
    exact Finset.sum_le_sum fun j _ =>
      prob_multiHopJoint_hop_le j setupAV specs adv hopOut V_I rootI
  exact hSplit.trans (add_le_add hOuterSum
    (prob_multiHopJoint_inner_le setupAV specs adv hopOut V_I rootI InnerBad))

end SharedOracleMultiHop

/-! ## Section 3: Constructive, Bridge-Free Per-Hop Narrow Packages (Pinned Intermediate + Terminal Modes) -/

section ConstructiveNarrowHops

/-- **Constructive Option C (`SingleCircuit`, 1-shard pinned multi-arity) intermediate narrow hop**
for `MultiStark.StarkShrinkNarrow.recursionProgram` (`stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`, `Pf.bounds.shards = 1`,
`Pf.bounds.messages = 0`). Matches real production intermediate hops verified by
`StarkVerifierOuterHop` (`SystemDeserialize.lean`, `tiling2_backend.rs`) and does **NOT** require
`Pinned.keyHasUnsegmentedRom = false`. -/
structure NarrowSinglePinnedHop where
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **Constructive Option B (`MixedCompact`, 1-shard pinned multi-arity strict) intermediate narrow
hop** for `MultiStark.StarkShrinkNarrow.recursionProgram` (`stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`,
`Pf.rejectInactivePreprocessed = true`, `Pf.bounds.shards = 1`, `Pf.bounds.messages = 0`). -/
structure NarrowMixedStrictPinnedHop where
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  hrej : Pf.rejectInactivePreprocessed = true
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **Constructive Option C (`SingleCircuit`, transparent, unguarded) terminal narrow hop** for
`MultiStark.StarkShrinkNarrow.recursionProgram` (ZERO `OuterTiling2SingleMirrorBridge`). -/
structure NarrowSingleTransparentHop where
  balance : Bool
  rejectInactive : Bool
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerTiling2Profile balance rejectInactive profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- **Constructive Option B (`MixedCompact`, transparent, strict unguarded) narrow hop** for
`MultiStark.StarkShrinkNarrow.recursionProgram` (ZERO `OuterTiling2MixedMirrorBridge`). -/
structure NarrowMixedStrictTransparentHop where
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerProfileStrict false profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- **Constructive Option C (`SingleCircuit`, pinned-VK hiding `--stark-zk`, unguarded) narrow hop**
for `MultiStark.StarkShrinkNarrow.recursionProgram` (ZERO `OuterTiling2SingleMirrorBridge`). -/
structure NarrowSingleZkPinnedVkHop where
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hacc : outerAccepts true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- **Constructive Option B (`MixedCompact`, pinned-VK hiding `--stark-zk`, strict unguarded)
narrow hop** for `MultiStark.StarkShrinkNarrow.recursionProgram`
(ZERO `OuterTiling2MixedMirrorBridge`). -/
structure NarrowMixedStrictZkPinnedVkHop where
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  hm : Refine.Outer.NarrowRec.Matches prep
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  hret : tiling2RetainedOkB retainedNamesRec LO.base = true
  hacc : outerAcceptsStrict true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- **Unified constructive narrow-tiling hop (`ConstructiveNarrowHop`):**
supports all 6 bridge-free `LeanTiling2V1` modes:
- 2 **1-shard pinned multi-arity intermediate modes** (`singlePinnedMultiArity`,
  `mixedStrictPinnedMultiArity`: `stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`, verified
  inside the successor hop's `StarkVerifierOuterHop`), and
- 4 **terminal unpinned / hiding modes** (`singleTransparent`, `mixedStrictTransparent`,
  `singleZkPinnedVk`, `mixedStrictZkPinnedVk`), restricted via `ValidMultiHopSchedule` to the
  outermost terminal hop `Fin.last m`! -/
inductive ConstructiveNarrowHop where
  | singlePinnedMultiArity (h : NarrowSinglePinnedHop)
  | mixedStrictPinnedMultiArity (h : NarrowMixedStrictPinnedHop)
  | singleTransparent (h : NarrowSingleTransparentHop)
  | mixedStrictTransparent (h : NarrowMixedStrictTransparentHop)
  | singleZkPinnedVk (h : NarrowSingleZkPinnedVkHop)
  | mixedStrictZkPinnedVk (h : NarrowMixedStrictZkPinnedVkHop)

namespace ConstructiveNarrowHop

def base : ConstructiveNarrowHop → Tiling2ExportBase
  | .singlePinnedMultiArity h => h.LO.base
  | .mixedStrictPinnedMultiArity h => h.LO.base
  | .singleTransparent h => h.LO.base
  | .mixedStrictTransparent h => h.LO.base
  | .singleZkPinnedVk h => h.LO.base
  | .mixedStrictZkPinnedVk h => h.LO.base

def vkBytes : ConstructiveNarrowHop → ByteArray
  | .singlePinnedMultiArity h => h.vkBytes
  | .mixedStrictPinnedMultiArity h => h.vkBytes
  | .singleTransparent h => h.vkBytes
  | .mixedStrictTransparent h => h.vkBytes
  | .singleZkPinnedVk h => h.vkBytes
  | .mixedStrictZkPinnedVk h => h.vkBytes

def isPinned : ConstructiveNarrowHop → Bool
  | .singlePinnedMultiArity _ => true
  | .mixedStrictPinnedMultiArity _ => true
  | _ => false

def isZk : ConstructiveNarrowHop → Bool
  | .singleZkPinnedVk _ => true
  | .mixedStrictZkPinnedVk _ => true
  | _ => false

def AttO : ConstructiveNarrowHop → Type
  | .singlePinnedMultiArity _ => Digest × PinnedBatch
  | .mixedStrictPinnedMultiArity _ => Digest × PinnedBatch
  | .singleTransparent _ =>
      Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .mixedStrictTransparent _ =>
      Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .singleZkPinnedVk _ => Digest × ZkSingleAttempt
  | .mixedStrictZkPinnedVk _ => Digest × ZkSingleAttempt

def preambleOf : ConstructiveNarrowHop → ByteArray × ByteArray → BatchPreamble Goldilocks Digest
  | .singlePinnedMultiArity _, cp => (pinnedBatchOf cp.2).batch.preamble
  | .mixedStrictPinnedMultiArity _, cp => (pinnedBatchOf cp.2).batch.preamble
  | .singleTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .singleZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble

noncomputable def setupQueries : ConstructiveNarrowHop → ℕ
  | .singlePinnedMultiArity h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictPinnedMultiArity h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .singleTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .singleZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T

noncomputable def verifyQueries : ConstructiveNarrowHop → ℕ
  | .singlePinnedMultiArity h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .mixedStrictPinnedMultiArity h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .singleTransparent h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .mixedStrictTransparent h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .singleZkPinnedVk h =>
      fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1
  | .mixedStrictZkPinnedVk h =>
      fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1

def isTransparent : ConstructiveNarrowHop → Bool
  | .singlePinnedMultiArity _ => true
  | .mixedStrictPinnedMultiArity _ => true
  | .singleTransparent _ => true
  | .mixedStrictTransparent _ => true
  | .singleZkPinnedVk _ => false
  | .mixedStrictZkPinnedVk _ => false

/-- Verified `ThreeStageOuterSpec` + per-hop soundness package extracted constructively from any
`ConstructiveNarrowHop` (ZERO `MirrorBridge` hypothesis!). -/
structure Bound (h : ConstructiveNarrowHop) where
  spec : ThreeStageOuterSpec Digest h.AttO
  setupQ_eq : spec.queryBoundSetupO = h.setupQueries
  verifyQ_eq : spec.queryBoundVerifyO = h.verifyQueries
  stmt_eq : spec.OuterStmt = fun _ cp =>
    OuterTiling2NarrowMirrorLenientHolds h.base (h.preambleOf cp)
  sound_124_of_transparent :
    h.isTransparent = true →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124
  sound_123_7 :
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries +
            (if h.isTransparent then W else 0) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

private theorem div_pow124_le_rpow123_7 {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ (124 : ℕ) ≤ x / (2 : ℝ) ^ (123.7 : ℝ) := by
  have hpow : (2 : ℝ) ^ (123.7 : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 124]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-- Constructive per-hop discharge for Option C 1-shard pinned multi-arity intermediate hop
(`NarrowSinglePinnedHop`). -/
theorem toBound_singlePinnedMultiArity (h : NarrowSinglePinnedHop) :
    Nonempty (Bound (.singlePinnedMultiArity h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_narrowPinned_tiling2Single_obs_sound_bits_124
      h.hpre h.hS1 h.hM0 h.LO h.hdec h.hsys h.hkc
  let specO := (narrowPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (pinnedBatchOf cp.2).batch.preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.singlePinnedMultiArity h) + Q) +
              verifyQueries (.singlePinnedMultiArity h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, narrowPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ hW output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
        h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option B strict 1-shard pinned multi-arity intermediate hop
(`NarrowMixedStrictPinnedHop`). -/
theorem toBound_mixedStrictPinnedMultiArity (h : NarrowMixedStrictPinnedHop) :
    Nonempty (Bound (.mixedStrictPinnedMultiArity h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_narrowPinned_tiling2Mixed_obs_sound_bits_124
      h.hpre h.hS1 h.hM0 h.hrej h.LO h.hdec h.hsys h.hkc
  let specO := (narrowPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (pinnedBatchOf cp.2).batch.preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.mixedStrictPinnedMultiArity h) + Q) +
              verifyQueries (.mixedStrictPinnedMultiArity h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, narrowPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ hW output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
        h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option C transparent (`NarrowSingleTransparentHop`). -/
theorem toBound_singleTransparent (h : NarrowSingleTransparentHop) :
    Nonempty (Bound (.singleTransparent h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.singleTransparent h) + Q) +
              verifyQueries (.singleTransparent h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ
      (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_narrowOuterHopLoad) output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
        h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option B strict transparent
(`NarrowMixedStrictTransparentHop`). -/
theorem toBound_mixedStrictTransparent (h : NarrowMixedStrictTransparentHop) :
    Nonempty (Bound (.mixedStrictTransparent h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.mixedStrictTransparent h) + Q) +
              verifyQueries (.mixedStrictTransparent h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ
      (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_narrowOuterHopLoad) output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
        h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option C pinned-VK hiding `--stark-zk`
(`NarrowSingleZkPinnedVkHop`). -/
theorem toBound_singleZkPinnedVk (h : NarrowSingleZkPinnedVkHop) :
    ∃ Pf, outerProfile true h.profile = some Pf ∧
      Pf.verifyCompactZkBytes h.vkBytes h.claims h.proof = true ∧
      Nonempty (Bound (.singleZkPinnedVk h)) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
  refine ⟨Pf, hP, hv, ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun ht => by simp [isTransparent] at ht
    sound_123_7 := fun A adv Q _ hQ _ output => by
      dsimp only [specO, outerZkImportedSpec, ThreeStageOuterSpec.withStmt,
        setupQueries, verifyQueries, isTransparent]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (hObs A adv Q hQ output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
          h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  }⟩⟩

/-- Constructive per-hop discharge for Option B strict pinned-VK hiding `--stark-zk`
(`NarrowMixedStrictZkPinnedVkHop`). -/
theorem toBound_mixedStrictZkPinnedVk (h : NarrowMixedStrictZkPinnedVkHop) :
    ∃ Pf, outerProfileStrict true h.profile = some Pf ∧
      Pf.verifyCompactZkBytes h.vkBytes h.claims h.proof = true ∧
      Nonempty (Bound (.mixedStrictZkPinnedVk h)) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2NarrowMirrorLenientHolds h.LO.base
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
  refine ⟨Pf, hP, hv, ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun ht => by simp [isTransparent] at ht
    sound_123_7 := fun A adv Q _ hQ _ output => by
      dsimp only [specO, outerZkImportedSpec, ThreeStageOuterSpec.withStmt,
        setupQueries, verifyQueries, isTransparent]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (hObs A adv Q hQ output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient h.prep h.hm h.LO
          h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  }⟩⟩

/-- Every `ConstructiveNarrowHop` constructively admits a bridge-free `Bound h`. -/
theorem toBound (h : ConstructiveNarrowHop) : Nonempty (Bound h) := by
  cases h with
  | singlePinnedMultiArity h => exact toBound_singlePinnedMultiArity h
  | mixedStrictPinnedMultiArity h => exact toBound_mixedStrictPinnedMultiArity h
  | singleTransparent h => exact toBound_singleTransparent h
  | mixedStrictTransparent h => exact toBound_mixedStrictTransparent h
  | singleZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_singleZkPinnedVk h
    exact hb
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_mixedStrictZkPinnedVk h
    exact hb

end ConstructiveNarrowHop

/-! ### Multi-Hop Schedule Validity & Explicit Hop Claim-Chaining Predicates (Finding 19) -/

/-- **Production multi-hop schedule invariant (`ValidMultiHopSchedule`):**
every non-terminal hop `i < m` (verified inside hop `i + 1` by `StarkVerifierOuterHop`) MUST be a
1-shard pinned multi-arity transparent hop (`stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`),
excluding both unpinned `toSystem` (Finding 18B) and hiding `--stark-zk` (ZK-inner-hop
impossibility). Only the outermost terminal hop `Fin.last m` may be unpinned transparent or
pinned-VK `--stark-zk`. -/
def ValidMultiHopSchedule {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop) : Prop :=
  ∀ i : Fin m, (hops i.castSucc).isPinned = true

/-- Every intermediate hop in a `ValidMultiHopSchedule` is transparent (never `--stark-zk`). -/
theorem ValidMultiHopSchedule.inter_isTransparent {m : ℕ}
    {hops : Fin (m + 1) → ConstructiveNarrowHop}
    (hSched : ValidMultiHopSchedule hops) (i : Fin m) :
    (hops i.castSucc).isTransparent = true := by
  have hp := hSched i
  cases h : hops i.castSucc <;> simp [ConstructiveNarrowHop.isPinned, h] at hp <;> rfl

/-- Every intermediate hop in a `ValidMultiHopSchedule` is non-ZK. -/
theorem ValidMultiHopSchedule.inter_not_zk {m : ℕ}
    {hops : Fin (m + 1) → ConstructiveNarrowHop}
    (hSched : ValidMultiHopSchedule hops) (i : Fin m) :
    (hops i.castSucc).isZk = false := by
  have hp := hSched i
  cases h : hops i.castSucc <;> simp [ConstructiveNarrowHop.isPinned, h] at hp <;> rfl

/-- `Fin.snoc` of `m` pinned intermediate hops and ANY terminal hop (pinned, unpinned transparent,
or pinned-VK `--stark-zk`) always satisfies `ValidMultiHopSchedule`. -/
theorem validMultiHopSchedule_snoc {m : ℕ}
    (inter : Fin m → ConstructiveNarrowHop)
    (hInter : ∀ i : Fin m, (inter i).isPinned = true)
    (finalHop : ConstructiveNarrowHop) :
    ValidMultiHopSchedule (Fin.snoc inter finalHop) := by
  intro i
  simpa [Fin.snoc_castSucc] using hInter i

/-- **Static explicit hop claim-chaining predicate (`NarrowHopChainValid`):**
genuinely links consecutive hops `0 → 1 → … → m` in a `(m + 1)`-hop `ConstructiveNarrowHop` chain:
1. `ValidMultiHopSchedule hops` (all intermediate hops `i < m` are pinned multi-arity transparent);
2. `vkDig 0 = packDigest8V05 (AddressV05.blake3Pure innerVk)` and `cb 0 = innerClaims` (hop `0` binds to
   the inner `IXAGGR2` key and claims);
3. For every `i : Fin m`,
   `vkDig i.succ = packDigest8V05 (AddressV05.blake3Pure (hops i.castSucc).vkBytes)` and
   `cb i.succ = (hopOut i.castSucc).1` (hop `i + 1` verifies the exact VK digest and claims output
   of hop `i`);
4. Every hop `i : Fin (m + 1)` has `(cb i).size < 2 ^ 35` and preamble claims matching its
   `Tiling2RootSpec` at `MultiStark::verify_multi_stark_proof` on `[vkDig i, blake3(cb i)]`. -/
def NarrowHopChainValid {m : ℕ}
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (innerVk innerClaims : ByteArray)
    (hopOut : Fin (m + 1) → ByteArray × ByteArray)
    (vkDig : Fin (m + 1) → Digest8) (cb : Fin (m + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).base) : Prop :=
  ValidMultiHopSchedule hops ∧
  vkDig 0 = packDigest8V05 (_root_.AddressV05.blake3Pure innerVk) ∧
  cb 0 = innerClaims ∧
  (∀ i : Fin m, vkDig i.succ = packDigest8V05 (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes)) ∧
  (∀ i : Fin m, cb i.succ = (hopOut i.castSucc).1) ∧
  (∀ i : Fin (m + 1), (cb i).size < 2 ^ 35) ∧
  (∀ i : Fin (m + 1), (R i).name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry) ∧
  (∀ i : Fin (m + 1), (R i).args =
    [IxVM.Refinement.digest8Value (vkDig i),
     IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)))]) ∧
  (∀ i : Fin (m + 1),
    batchClaimsFp ((hops i).preambleOf (hopOut i)) =
      requestClaimRows (hops i).base.S (hops i).base.idOf (R i).root)

/-- **Runtime shared-oracle hop claim-chaining predicate (`MultiHopRuntimeChainValid`):**
links the sampled inner root `rootI = (encodeKey (keyWith kA kAV.1), cb 0, _)` to hop `0`, and
links every consecutive hop `i.castSucc → i.succ` via
`vkDig i.succ = packDigest8V05 (AddressV05.blake3Pure ((specs i.castSucc).vkBytesO (ks i.castSucc)))` and
`cb i.succ = (hopOut i.castSucc).1`, with matching `Tiling2RootSpec` claims at every hop. -/
def MultiHopRuntimeChainValid {m : ℕ}
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {AttO : Fin (m + 1) → Type}
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (kA : Key) (kAV : Digest × Digest) (ks : Fin (m + 1) → Digest)
    (hopOut : Fin (m + 1) → ByteArray × ByteArray) (rootI : ByteNode)
    (vkDig : Fin (m + 1) → Digest8) (cb : Fin (m + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).base) : Prop :=
  ValidMultiHopSchedule hops ∧
  rootI.1 = encodeKey (keyWith kA kAV.1) ∧
  vkDig 0 = packDigest8V05 (_root_.AddressV05.blake3Pure rootI.1) ∧
  cb 0 = rootI.2.1 ∧
  (∀ i : Fin m,
    vkDig i.succ = packDigest8V05 (_root_.AddressV05.blake3Pure ((specs i.castSucc).vkBytesO (ks i.castSucc)))) ∧
  (∀ i : Fin m, cb i.succ = (hopOut i.castSucc).1) ∧
  (∀ i : Fin (m + 1), (cb i).size < 2 ^ 35) ∧
  (∀ i : Fin (m + 1), (R i).name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry) ∧
  (∀ i : Fin (m + 1), (R i).args =
    [IxVM.Refinement.digest8Value (vkDig i),
     IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)))]) ∧
  (∀ i : Fin (m + 1),
    batchClaimsFp ((hops i).preambleOf (hopOut i)) =
      requestClaimRows (hops i).base.S (hops i).base.idOf (R i).root)

/-- **Chained multi-hop narrow-mirror predicate (`MultiHopChainedNarrowMirrorHolds`):**
bundles per-hop `MultiHopNarrowMirrorHolds` together with the explicit runtime claim-chaining
unchaining implication linking `(kA, rootI)` through consecutive hops `0 → 1 → … → m`. -/
def MultiHopChainedNarrowMirrorHolds {m : ℕ}
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {AttO : Fin (m + 1) → Type}
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (kA : Key) (kAV : Digest × Digest) (ks : Fin (m + 1) → Digest)
    (hopOut : Fin (m + 1) → ByteArray × ByteArray) (rootI : ByteNode) : Prop :=
  MultiHopNarrowMirrorHolds (fun i => (hops i).base)
    (fun i => (hops i).preambleOf (hopOut i)) ∧
  ∀ (vkDig : Fin (m + 1) → Digest8) (cb : Fin (m + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).base),
    MultiHopRuntimeChainValid hops specs kA kAV ks hopOut rootI vkDig cb R →
    MultiHopChainedMirrorUnchained vkDig cb

/-- Deterministically lifts `MultiHopNarrowMirrorHolds` to `MultiHopChainedNarrowMirrorHolds`. -/
theorem multiHopChainedNarrowMirrorHolds_of_mirror {m : ℕ}
    {hops : Fin (m + 1) → ConstructiveNarrowHop}
    {AttO : Fin (m + 1) → Type}
    {specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i)}
    {kA : Key} {kAV : Digest × Digest} {ks : Fin (m + 1) → Digest}
    {hopOut : Fin (m + 1) → ByteArray × ByteArray} {rootI : ByteNode}
    (hMir : MultiHopNarrowMirrorHolds (fun i => (hops i).base)
      (fun i => (hops i).preambleOf (hopOut i))) :
    MultiHopChainedNarrowMirrorHolds hops specs kA kAV ks hopOut rootI :=
  ⟨hMir, fun vkDig cb R hChain =>
    multiHopNarrowMirror_chain_lenient hMir vkDig cb
      hChain.2.2.2.2.2.2.1 R hChain.2.2.2.2.2.2.2.1 hChain.2.2.2.2.2.2.2.2.1
      hChain.2.2.2.2.2.2.2.2.2⟩

/-- **Deterministic static claim-chained soundness (`narrowHopChain_sound_lenient`):**
given `NarrowHopChainValid` and `MultiHopNarrowMirrorHolds`, every hop `0..m` unchains to
`verifyMultiStarkProofPureF = 1` at its chained `(vkDig i, cb i)` (up to a BLAKE3 collision). -/
theorem narrowHopChain_sound_lenient {m : ℕ}
    {hops : Fin (m + 1) → ConstructiveNarrowHop}
    {innerVk innerClaims : ByteArray}
    {hopOut : Fin (m + 1) → ByteArray × ByteArray}
    {vkDig : Fin (m + 1) → Digest8} {cb : Fin (m + 1) → ByteArray}
    {R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).base}
    (hValid : NarrowHopChainValid hops innerVk innerClaims hopOut vkDig cb R)
    (hMir : MultiHopNarrowMirrorHolds (fun i => (hops i).base)
      (fun i => (hops i).preambleOf (hopOut i))) :
    MultiHopChainedMirrorUnchained vkDig cb :=
  multiHopNarrowMirror_chain_lenient hMir vkDig cb
    hValid.2.2.2.2.2.1 R hValid.2.2.2.2.2.2.1 hValid.2.2.2.2.2.2.2.1 hValid.2.2.2.2.2.2.2.2

/-- **Deterministic static claim-chained fuel-64 upgrade (`narrowHopChain_sound_pinnedWeak_of_fuel64`):**
combines `NarrowHopChainValid` with `multiHopNarrowMirror_chain_pinnedWeak_of_fuel64`, upgrading
hop `0` to inner pinned binary segmented-ROM `Pinned.verifyBatchBytesPinnedWeak` and every
intermediate hop `i ≥ 1` to 1-shard pinned multi-arity `PinnedMultiArityOuterAccepted`. -/
theorem narrowHopChain_sound_pinnedWeak_of_fuel64 {m : ℕ}
    {fuels : Fin (m + 1) → Nat}
    {hops : Fin (m + 1) → ConstructiveNarrowHop}
    {innerVk innerClaims : ByteArray}
    {hopOut : Fin (m + 1) → ByteArray × ByteArray}
    {vkDig : Fin (m + 1) → Digest8} {cb : Fin (m + 1) → ByteArray}
    {R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).base}
    (hValid : NarrowHopChainValid hops innerVk innerClaims hopOut vkDig cb R)
    (hMir : MultiHopNarrowMirrorFHolds fuels (fun i => (hops i).base)
      (fun i => (hops i).preambleOf (hopOut i)))
    (hfuel0 : ∀ i : Fin (m + 1), i.val = 0 → fuels i ≤ 64)
    (hClose : ∀ (i : Fin (m + 1)) (kb pb : ByteArray)
        (sd cd : StarkWire.Digest32Words),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i →
      verifyMultiStarkProofPureF (fuels i) sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      if decide (i.val ≠ 0) then
        PinnedMultiArityOuterAccepted kb (cb i) pb
      else
        VerifierEntries.streamsFit
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = true ∧
        WireBridge.claimsAtMostOneOk
          (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
          (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧
        ∃ key : Key, decodeKey kb = some key ∧ Pinned.keyOk key = true ∧
          Pinned.keyHasUnsegmentedRom key = false ∧
          WireBridge.keyRowWeightsMirrorOk key = true ∧
          FixedTables.programKeyBoundsOk kb = true) :
    (∀ i : Fin (m + 1), ∃ (kb pb : ByteArray),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i ∧
      NarrowHopVerifierAccepted (decide (i.val ≠ 0)) kb (cb i) pb) ∨
    (∃ (i : Fin (m + 1)) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)) :=
  multiHopNarrowMirror_chain_pinnedWeak_of_fuel64 hMir hfuel0 vkDig cb
    hValid.2.2.2.2.2.1 R hValid.2.2.2.2.2.2.1 hValid.2.2.2.2.2.2.2.1 hValid.2.2.2.2.2.2.2.2 hClose

end ConstructiveNarrowHops

/-! ## Section 4: Master Arbitrary-`k`-Hop, 4-Hop, and 8-Hop (`maxAiurHops = 8`) Bridge-Free 3-Stage E2E Headlines -/

section MultiHopE2EHeadlines

/-- **Shared-oracle `(m + 1)`-hop transparent `LeanTiling2V1` + compiled-IxVM-in-Aggr `VSet.{u}`
122–123-bit E2E conclusion** (`workO / 2^124 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 122`-bit
max), enforcing:
- `ValidMultiHopSchedule hops` (all intermediate hops `i < m` are 1-shard pinned multi-arity
  transparent hops at `stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`), and
- explicit hop claim-chaining (`MultiHopChainedNarrowMirrorHolds`) linking `(kA, rootI)` through
  consecutive hops `0 → 1 → … → m` over ONE shared `ByteAns` random oracle, with ZERO
  `OuterTiling2*MirrorBridge` hypothesis. -/
def MultiHopTransparentVSetConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop)
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (sourceA : Generic.Source Fp) (entryA : String)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (l : TypedLinked)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (exV : Aiur.Execution.Export Fp) (idxV : Nat)
    (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
    (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray) : Prop :=
  ValidMultiHopSchedule hops ∧
  Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
  (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2NarrowMirrorLenientHolds (hops i).base ((hops i).preambleOf cp)) ∧
    ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      (∀ k Q, 0 ≤ κ k Q) →
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
          (∀ l n, Valid l n → IsAggrNode kA kV n →
            ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
              CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
              ∀ {tbl : List ByteArray}
                (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                (t : AggregatePure.AggrTreeWitness),
                t.rootStep = w →
                AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                AggregateSpec.AggrTreeCovered tbl t →
                AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                  (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                _root_.Aggr.AggrDerivation19 sem batchClaim
                  (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
          (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **Shared-oracle `(m + 1)`-hop heterogeneous (pinned multi-arity intermediate + terminal
transparent or pinned-VK `--stark-zk`, Options B & C) `LeanTiling2V1` + compiled-IxVM-in-Aggr
`VSet.{u}` 122–123-bit E2E conclusion** (`workO / 2^123.7 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum,
`≤ 122`-bit max), enforcing `ValidMultiHopSchedule hops` and explicit hop claim-chaining
(`MultiHopChainedNarrowMirrorHolds`) with ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
def MultiHopHeterogeneousVSetConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop)
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (sourceA : Generic.Source Fp) (entryA : String)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (l : TypedLinked)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (exV : Aiur.Execution.Export Fp) (idxV : Nat)
    (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
    (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray) : Prop :=
  ValidMultiHopSchedule hops ∧
  Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
  (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2NarrowMirrorLenientHolds (hops i).base ((hops i).preambleOf cp)) ∧
    ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      (∀ k Q, 0 ≤ κ k Q) →
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
          (∀ l n, Valid l n → IsAggrNode kA kV n →
            ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
              CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
              ∀ {tbl : List ByteArray}
                (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                (t : AggregatePure.AggrTreeWitness),
                t.rootStep = w →
                AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                AggregateSpec.AggrTreeCovered tbl t →
                AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                  (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                _root_.Aggr.AggrDerivation19 sem batchClaim
                  (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
          (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **Master Arbitrary `(m + 1)`-Hop Transparent All-`LeanTiling2V1` Core Combinator:**
Given `m + 1` transparent constructive narrow hops satisfying `ValidMultiHopSchedule hops`
(all intermediate hops `i < m` pinned multi-arity, terminal hop transparent), composes all `m + 1`
outer hops and the inner compiled-IxVM-in-aggregation 2-key PCD tree over ONE shared `ByteAns`
random oracle with explicit claim-chaining (`MultiHopChainedNarrowMirrorHolds`) and `124`-bit outer
sum + `123`-bit inner (`≤ 123`-bit sum / `≤ 122`-bit max + `∑ κ`) and ZERO `MirrorBridge` hypothesis! -/
private theorem compiled_ixvm_multihop_transparent_core_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, hMod, hpinF, hclV, hchkV, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q WO hQ hWO hopOut rootI hCl WI hWI d
    NS NTO NVO Q_in W_in workHop workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / 2 ^ 124 := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_124_of_transparent (hTrans j) ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (specs j).verifyO
            ((specs j).setupO.bind fun kj =>
              (multiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specs adv ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (specs j).attemptO p.1 (hopOut j p.2))) []) ≤
      workO / 2 ^ 124 := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / 2 ^ 124 := Finset.sum_le_sum fun j _ => hPerHop j
      _ = workO / 2 ^ 124 := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : Digest × Digest) (a : A) (nI : ByteNode),
      ¬ MultiHopChainedNarrowMirrorHolds hops specs kA kAV ks (fun i => hopOut i (kAV, a)) nI →
      ∃ j : Fin (m + 1), ¬ (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a nI hNot
    by_contra hAll
    apply hNot
    refine multiHopChainedNarrowMirrorHolds_of_mirror fun j => ?_
    have hj : (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
      by_contra hnj
      exact hAll ⟨j, hnj⟩
    rw [(bounds j).stmt_eq] at hj
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _ _) id⟩) _ _
  have hUnion :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_multiHopJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specs adv hopOut R.verifier rootI
      (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact ((hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ⟨h123, h122⟩ := outer124_add_aggr123_le (wA := workI) hWorkO_nn (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master Arbitrary `(m + 1)`-Hop Heterogeneous (Pinned Multi-Arity Intermediate + Terminal
Transparent or Pinned-VK `--stark-zk`, Options B & C) `LeanTiling2V1` Core Combinator:**
Requires `ValidMultiHopSchedule hops` (every intermediate hop `i < m` is a 1-shard pinned
multi-arity transparent hop; only the terminal hop `Fin.last m` may be unpinned transparent or
pinned-VK `--stark-zk`!), delivering `≤ workO / 2 ^ 123.7 + workI / 2 ^ 123 + ∑ κ` (`≤ 123`-bit sum
/ `≤ 122`-bit max + `∑ κ`) with explicit hop claim-chaining (`MultiHopChainedNarrowMirrorHolds`)
over ONE shared `ByteAns` random oracle and ZERO `MirrorBridge` hypothesis! -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, hMod, hpinF, hclV, hchkV, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q WO hQ hWO hopOut rootI hCl WI hWI d
    NS NTO NVO Q_in W_in workHop workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_123_7 ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (specs j).OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (specs j).OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (specs j).verifyO
            ((specs j).setupO.bind fun kj =>
              (multiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specs adv ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (specs j).attemptO p.1 (hopOut j p.2))) []) ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / (2 : ℝ) ^ (123.7 : ℝ) :=
            Finset.sum_le_sum fun j _ => hPerHop j
      _ = workO / (2 : ℝ) ^ (123.7 : ℝ) := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : Digest × Digest) (a : A) (nI : ByteNode),
      ¬ MultiHopChainedNarrowMirrorHolds hops specs kA kAV ks (fun i => hopOut i (kAV, a)) nI →
      ∃ j : Fin (m + 1), ¬ (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a nI hNot
    by_contra hAll
    apply hNot
    refine multiHopChainedNarrowMirrorHolds_of_mirror fun j => ?_
    have hj : (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
      by_contra hnj
      exact hAll ⟨j, hnj⟩
    rw [(bounds j).stmt_eq] at hj
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (specs j).OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _ _) id⟩) _ _
  have hUnion :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_multiHopJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specs adv hopOut R.verifier rootI
      (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact ((hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le hWorkO_nn
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-! ### Uniform-Mode Arbitrary `(m + 1)`-Hop Bridge-Free Headlines (4 Homogeneous Families) -/

section HomogeneousMultiHop

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
    DynamicLinkStatement LinkedCircuitEntry}
  {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
  {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric false rowCap fuelEraseMin
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      0 constFold = true)
  (s₀ : Digest)

include hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
  hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** `m` 1-shard pinned multi-arity
intermediate hops (`stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`) + `1` terminal
transparent hop (`Fin.snoc`), with explicit claim-chaining and ZERO `MirrorBridge` hypothesis! -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_transparent_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
    (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
    (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, STRICT UNGUARDED) Constructive
Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** `m` 1-shard pinned multi-arity strict
intermediate hops + `1` terminal strict transparent hop (`Fin.snoc`), ZERO `MirrorBridge`! -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_transparent_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
    (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
    (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, UNGUARDED)
Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** `m` 1-shard pinned
multi-arity transparent intermediate hops + `1` terminal pinned-VK `--stark-zk` hop (`Fin.last m`,
closing ZK-inner-hop impossibility!), plus terminal `outerProfile true` acceptance witness! -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  And.intro
    (by
      obtain ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_singleZkPinnedVk finalHop
      exact ⟨Pf, hP, hv⟩)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
      hΩ (sem := sem) (batchClaim := batchClaim)
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT
UNGUARDED) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** `m` 1-shard
pinned multi-arity strict intermediate hops + `1` terminal pinned-VK `--stark-zk` hop (`Fin.last m`),
plus terminal `outerProfileStrict true` acceptance witness! -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  And.intro
    (by
      obtain ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk finalHop
      exact ⟨Pf, hP, hv⟩)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
      hΩ (sem := sem) (batchClaim := batchClaim)
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀)

/-! ### Concrete 4-Hop (`compactFourHops = 4`) Constructive Bridge-Free Headlines -/

/-- **4-Hop Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive Bridge-Free E2E
(3 pinned multi-arity intermediate hops + 1 transparent terminal hop).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 3)
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **4-Hop Transparent Option B (`MixedCompact`, STRICT UNGUARDED) Constructive Bridge-Free E2E
(3 pinned multi-arity strict intermediate hops + 1 strict transparent terminal hop).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 3)
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **4-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free E2E (3 pinned multi-arity intermediate hops + 1 pinned-VK `--stark-zk` terminal hop).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **4-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT UNGUARDED) Constructive
Bridge-Free E2E (3 pinned multi-arity strict intermediate hops + 1 pinned-VK `--stark-zk` terminal hop).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **4-Hop Heterogeneous (Pinned Multi-Arity Intermediate + Terminal Transparent or Pinned-VK
`--stark-zk`, Options B & C) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hops hSched hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ### Concrete 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Constructive Bridge-Free Headlines -/

/-- **8-Hop (`maxAiurHops = 8`) Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free E2E (7 pinned multi-arity intermediate hops + 1 transparent terminal hop).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 7)
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`) Transparent Option B (`MixedCompact`, STRICT UNGUARDED)
Constructive Bridge-Free E2E (7 pinned multi-arity strict intermediate hops + 1 strict transparent
terminal hop).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 7)
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`,
UNGUARDED) Constructive Bridge-Free E2E (7 pinned multi-arity intermediate hops + 1 pinned-VK
`--stark-zk` terminal hop).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT
UNGUARDED) Constructive Bridge-Free E2E (7 pinned multi-arity strict intermediate hops + 1
pinned-VK `--stark-zk` terminal hop).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`) Heterogeneous (7 Pinned Multi-Arity Intermediate Hops + 1 Terminal
Transparent or Pinned-VK `--stark-zk` Hop, Options B & C) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hops hSched hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

end HomogeneousMultiHop

end MultiHopE2EHeadlines

/-! ## Section 4B: Mandatory Non-Vacuity Inhabitation Witnesses (Zero Cheating, Finding 19) -/

section NonVacuityWitnesses

/-- Concrete 1-circuit unsegmented-ROM `KeyCircuit` (`preprocessedHeight = 2`, lookup reading
`Const(2)` (`ROM`) and `Var(Main, 0)`): genuinely triggers `Pinned.keyHasUnsegmentedRom = true`
(the exact Finding 18C condition that made previous `k ≥ 2` `hClose` vacuous!). -/
def demoUnsegRomCircuit : Wire.KeyCircuit :=
  { mainWidth := 1
    preprocessedWidth := 1
    preprocessedHeight := 2
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 3
    graph :=
      { nodes := #[.const (Goldilocks.ofNat 2), .const (Goldilocks.ofNat 1),
                   .var ⟨.main, false, 0⟩]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0, 2] }] } }

/-- Concrete fixed trace matching `demoUnsegRomCircuit` (`preprocessedHeight = 2`, `width = 1`). -/
def demoUnsegRomTrace : FixedTrace Goldilocks :=
  #[#[#[Goldilocks.ofNat 0], #[Goldilocks.ofNat 1]]]

/-- Concrete `balanced` (`L = 8`, `stage1Pinning = true`) pinned multi-arity header parameters. -/
def demoPinnedBalancedParams : Wire.KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 58, commitPowBits := 0, queryPowBits := 28, stage1Pinning := true }

/-- Concrete `ultraZk` (`L = 10`, `stage1Pinning = true`) pinned multi-arity header parameters. -/
def demoPinnedUltraZkParams : Wire.KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 55, commitPowBits := 0, queryPowBits := 30, stage1Pinning := true }

/-- Concrete unpinned `balanced` (`stage1Pinning = false`) terminal outer key parameters. -/
def demoTerminalBalancedParams : Wire.KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 58, commitPowBits := 0, queryPowBits := 28, stage1Pinning := false }

private def demoCircuitUserMax : Array Nat := #[0]

/-- Concrete outer-hop wire key for `demoUnsegRomCircuit` with parameters `p`, VK digest `v`, and fixed root `d`. -/
def demoKeyWithDigest (p : Wire.KeyParams) (v d : Digest) : Key :=
  { vkDigest := v
    params := p
    circuits := #[demoUnsegRomCircuit]
    preprocessedCommit := some #[d]
    preprocessedIndices := #[some 0] }

/-- Concrete outer-hop wire key for `demoUnsegRomCircuit` with parameters `p` and fixed root `d`. -/
def demoKeyOf (p : Wire.KeyParams) (d : Digest) : Key :=
  demoKeyWithDigest p (Wire.vkDigestOf #[demoUnsegRomCircuit] demoCircuitUserMax) d

/-- Concrete decoded pinned `System` for `demoUnsegRomCircuit` with parameters `p` (without commitment). -/
def demoSysBase (p : Wire.KeyParams) : System Goldilocks Digest :=
  { circuits := #[demoUnsegRomCircuit.toCircuit]
    preprocessedCommit := none
    preprocessedIndices := #[some 0]
    fri := p.toFriParams
    maxLogDegree := Wire.twoAdicity - p.logBlowup }

/-- Concrete decoded pinned `System` for `demoKeyOf p d`. -/
def demoSysOf (p : Wire.KeyParams) (d : Digest) : System Goldilocks Digest :=
  { demoSysBase p with preprocessedCommit := some d }

/-- Concrete decoded unpinned `System` for `demoUnsegRomCircuit` with parameters `p` (without commitment). -/
def demoSysBaseUnpinned (p : Wire.KeyParams) : System Goldilocks Digest :=
  { circuits := #[demoUnsegRomCircuit.toCircuit]
    preprocessedCommit := none
    preprocessedIndices := #[some 0]
    fri := p.toFriParams
    maxLogDegree := Wire.unpinnedMaxLogLdeHeight - p.logBlowup }

/-- Concrete decoded unpinned `System` for `demoKeyOf p d`. -/
def demoSysOfUnpinned (p : Wire.KeyParams) (d : Digest) : System Goldilocks Digest :=
  { demoSysBaseUnpinned p with preprocessedCommit := some d }

/-- Concrete 1-shard pinned `balanced` intermediate profile (`rows = 2`, `lookupRows = 2`,
`stage1Pinning = true`, `L = 8`, `rejectInactivePreprocessed = true`). -/
def demoPinnedBalancedProfile : Profile :=
  { fri := FriParams.compact400KBBalanced
    bounds := { outerBounds with rows := 2, lookupRows := 2 }
    listSize := Preset.balanced.listBound
    zk := false
    stage1Pinning := true
    statementChecks := false
    rejectInactivePreprocessed := true }

/-- Concrete 1-shard pinned `ultraZk` intermediate profile (`rows = 2`, `lookupRows = 2`,
`stage1Pinning = true`, `L = 10`, `rejectInactivePreprocessed = true`). -/
def demoPinnedUltraZkProfile : Profile :=
  { fri := FriParams.ultraCompact400KBZk
    bounds := { outerBounds with rows := 2, lookupRows := 2 }
    listSize := Preset.ultraZk.listBound
    zk := false
    stage1Pinning := true
    statementChecks := false
    rejectInactivePreprocessed := true }

private theorem demoCircuit_validate_lb4 :
    (#[demoUnsegRomCircuit]).mapM (Wire.KeyCircuit.validate 4) = some demoCircuitUserMax := by
  decide +kernel

private theorem demoKeyWithDigest_wireOk (p : Wire.KeyParams) (v d : Digest) :
    (demoKeyWithDigest p v d).wireOk = (demoKeyWithDigest p default default).wireOk := rfl

private theorem demoKeyWithDigest_trailerOk (p : Wire.KeyParams) (v d : Digest) :
    (demoKeyWithDigest p v d).trailerOk = (demoKeyWithDigest p default default).trailerOk := rfl

private theorem demoKeyWithDigest_keyOk_false_of_lb4 (p : Wire.KeyParams) (v d : Digest)
    (hlb : p.logBlowup = 4) :
    Pinned.keyOk (demoKeyWithDigest p v d) = false := by
  simp [Pinned.keyOk, Pinned.keyAdmissionOk, Pinned.keyFloorOk, Aiur.meetsInnerProvedPreset,
    demoKeyWithDigest, hlb]

private theorem demoKeyWithDigest_keyHasUnsegmentedRom (p : Wire.KeyParams) (v d : Digest) :
    Pinned.keyHasUnsegmentedRom (demoKeyWithDigest p v d) =
      Pinned.keyHasUnsegmentedRom (demoKeyWithDigest p default default) := rfl

private theorem demoSysOf_fixedRoot (p : Wire.KeyParams) (d : Digest) :
    FixedKeygen.fixedRoot (demoSysOf p d) demoUnsegRomTrace =
      FixedKeygen.fixedRoot (demoSysBase p) demoUnsegRomTrace := rfl

private theorem demoSysOfUnpinned_fixedRoot (p : Wire.KeyParams) (d : Digest) :
    FixedKeygen.fixedRoot (demoSysOfUnpinned p d) demoUnsegRomTrace =
      FixedKeygen.fixedRoot (demoSysBaseUnpinned p) demoUnsegRomTrace := rfl

private theorem demoSysOf_fixedTraceOk (p : Wire.KeyParams) (d : Digest) :
    KeyChecks.fixedTraceOk (demoSysOf p d) demoUnsegRomTrace =
      KeyChecks.fixedTraceOk (demoSysBase p) demoUnsegRomTrace := rfl

private theorem demoSysOf_pinnedSysOk (P : Profile) (pre : Preset) (p : Wire.KeyParams) (d : Digest) :
    KeyChecks.pinnedSysOk P pre (demoSysOf p d) false true =
      KeyChecks.pinnedSysOk P pre (demoSysBase p) false true := rfl

private theorem demoSysOf_pinnedGateOk (P : Profile) (p : Wire.KeyParams) (d : Digest) :
    KeyChecks.pinnedGateOk P (demoSysOf p d) = KeyChecks.pinnedGateOk P (demoSysBase p) := rfl

private theorem demoSysOfUnpinned_fixedTraceOk (p : Wire.KeyParams) (d : Digest) :
    KeyChecks.fixedTraceOk (demoSysOfUnpinned p d) demoUnsegRomTrace =
      KeyChecks.fixedTraceOk (demoSysBaseUnpinned p) demoUnsegRomTrace := rfl

private theorem demoSysOfUnpinned_oneShardSysOk (P : Profile) (pre : Preset) (p : Wire.KeyParams)
    (d : Digest) :
    KeyChecks.oneShardSysOk P pre (demoSysOfUnpinned p d) false true =
      KeyChecks.oneShardSysOk P pre (demoSysBaseUnpinned p) false true := rfl

private theorem demoSysOfUnpinned_oneShardGateOk (P : Profile) (p : Wire.KeyParams) (d : Digest) :
    KeyChecks.oneShardGateOk P (demoSysOfUnpinned p d) =
      KeyChecks.oneShardGateOk P (demoSysBaseUnpinned p) := rfl

private theorem demoSysOfUnpinned_pinnedFixedMetaOk (p : Wire.KeyParams) (d : Digest) :
    pinnedFixedMetaOk (demoSysOfUnpinned p d) (some #[d]) =
      pinnedFixedMetaOk (demoSysBaseUnpinned p) (some #[default]) := rfl

private theorem demoKeyOf_check (p : Wire.KeyParams) (d : Digest)
    (hp : p.ok = true) (hlb : p.logBlowup = 4)
    (htr : (demoKeyWithDigest p default default).trailerOk = true) :
    (demoKeyOf p d).check = true := by
  have htr' : (demoKeyOf p d).trailerOk = true :=
    (demoKeyWithDigest_trailerOk p _ d).trans htr
  unfold Wire.Key.check
  rw [htr']
  simp only [demoKeyOf, demoKeyWithDigest, hp, hlb, demoCircuit_validate_lb4, beq_self_eq_true,
    Bool.and_self]

private theorem demoPinnedBalanced_toPinnedSystem (d : Digest) :
    (demoKeyOf demoPinnedBalancedParams d).toPinnedSystem =
      some (demoSysOf demoPinnedBalancedParams d) := by
  simp [Wire.Key.toPinnedSystem, Wire.Key.buildSystem, demoKeyOf, demoKeyWithDigest, demoSysOf,
    demoSysBase, demoPinnedBalancedParams]

private theorem demoPinnedUltraZk_toPinnedSystem (d : Digest) :
    (demoKeyOf demoPinnedUltraZkParams d).toPinnedSystem =
      some (demoSysOf demoPinnedUltraZkParams d) := by
  simp [Wire.Key.toPinnedSystem, Wire.Key.buildSystem, demoKeyOf, demoKeyWithDigest, demoSysOf,
    demoSysBase, demoPinnedUltraZkParams]

private theorem demoTerminalBalanced_toSystem (d : Digest) :
    (demoKeyOf demoTerminalBalancedParams d).toSystem =
      some (demoSysOfUnpinned demoTerminalBalancedParams d) := by
  simp [Wire.Key.toSystem, Wire.Key.buildSystem, demoKeyOf, demoKeyWithDigest, demoSysOfUnpinned,
    demoSysBaseUnpinned, demoTerminalBalancedParams]

/-- **Concrete `m = 1` (2-hop) wire-key non-vacuity witness (`demoPinnedBalanced_2hop_key_nonvacuity`):**
constructively exhibits a real 1-shard pinned multi-arity `balanced` (`L = 8`) intermediate outer
key + fixed trace + terminal unpinned `balanced` outer key with explicit `blake3Pure` VK-hash
chaining, proving:
1. `decodeKey vk0 = some k0`, `k0.toPinnedSystem = some sys0`, `k0.toSystem = none` (`stage1Pinning = true`);
2. `Pinned.keyOk k0 = false` (Finding 18B — old binary `hClose` rejected it!) AND
   `Pinned.keyHasUnsegmentedRom k0 = true` (Finding 18C — old unsegmented-ROM guard rejected it!);
3. `narrowPinnedIntermediateProfile false true 2 2 "balanced" = some P0` AND
   `P0.keyChecksPinnedImported .balanced vk0 demoUnsegRomTrace false true = true` (CertiFRI's
   1-shard pinned multi-arity key check PASSES at `L = 8`!);
4. `KeyChecks.pinnedSysOk P0 .balanced sys0 false true = true` AND
   `KeyChecks.pinnedGateOk P0 sys0 = true`;
5. `decodeKey vk1 = some k1`, `k1.toSystem = some sys1`,
   `outerTiling2KeyCheckPinnedVk false true "balanced" vk1 = true`,
   `KeyChecks.fixedTraceOk sys1 demoUnsegRomTrace = true`,
   `k1.preprocessedCommit = some #[FixedKeygen.fixedRoot sys1 demoUnsegRomTrace]`;
6. Explicit `blake3Pure` VK-hash chaining `vkDig1 = packDigest8V05 (AddressV05.blake3Pure vk0)`. -/
theorem demoPinnedBalanced_2hop_key_nonvacuity :
    ∃ (P0 : Profile) (vk0 : ByteArray) (k0 : Key) (sys0 : System Goldilocks Digest)
      (vk1 : ByteArray) (k1 : Key) (sys1 : System Goldilocks Digest)
      (vkDig1 : Digest8),
      narrowPinnedIntermediateProfile false true 2 2 "balanced" = some P0 ∧
      decodeKey vk0 = some k0 ∧
      k0.toPinnedSystem = some sys0 ∧
      k0.toSystem = none ∧
      Pinned.keyOk k0 = false ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧
      P0.bounds.shards = 1 ∧
      P0.bounds.messages = 0 ∧
      P0.rejectInactivePreprocessed = true ∧
      KeyChecks.pinnedSysOk P0 .balanced sys0 false true = true ∧
      KeyChecks.pinnedGateOk P0 sys0 = true ∧
      P0.keyChecksPinnedImported .balanced vk0 demoUnsegRomTrace false true = true ∧
      decodeKey vk1 = some k1 ∧
      k1.toSystem = some sys1 ∧
      outerTiling2KeyCheckPinnedVk false true "balanced" vk1 = true ∧
      KeyChecks.fixedTraceOk sys1 demoUnsegRomTrace = true ∧
      k1.preprocessedCommit = some #[FixedKeygen.fixedRoot sys1 demoUnsegRomTrace] ∧
      vkDig1 = packDigest8V05 (_root_.AddressV05.blake3Pure vk0) := by
  -- Abstract `d0`, `d1`, and `vkd` as opaque variables so kernel typechecking never unfolds BLAKE3!
  let helper : ∀ (vkd d0 d1 : Digest),
      vkd = Wire.vkDigestOf #[demoUnsegRomCircuit] demoCircuitUserMax →
      d0 = FixedKeygen.fixedRoot (demoSysBase demoPinnedBalancedParams) demoUnsegRomTrace →
      d1 = FixedKeygen.fixedRoot (demoSysBaseUnpinned demoTerminalBalancedParams) demoUnsegRomTrace →
      ∃ (P0 : Profile) (vk0 : ByteArray) (k0 : Key) (sys0 : System Goldilocks Digest)
        (vk1 : ByteArray) (k1 : Key) (sys1 : System Goldilocks Digest)
        (vkDig1 : Digest8),
        narrowPinnedIntermediateProfile false true 2 2 "balanced" = some P0 ∧
        decodeKey vk0 = some k0 ∧
        k0.toPinnedSystem = some sys0 ∧
        k0.toSystem = none ∧
        Pinned.keyOk k0 = false ∧
        Pinned.keyHasUnsegmentedRom k0 = true ∧
        P0.bounds.shards = 1 ∧
        P0.bounds.messages = 0 ∧
        P0.rejectInactivePreprocessed = true ∧
        KeyChecks.pinnedSysOk P0 .balanced sys0 false true = true ∧
        KeyChecks.pinnedGateOk P0 sys0 = true ∧
        P0.keyChecksPinnedImported .balanced vk0 demoUnsegRomTrace false true = true ∧
        decodeKey vk1 = some k1 ∧
        k1.toSystem = some sys1 ∧
        outerTiling2KeyCheckPinnedVk false true "balanced" vk1 = true ∧
        KeyChecks.fixedTraceOk sys1 demoUnsegRomTrace = true ∧
        k1.preprocessedCommit = some #[FixedKeygen.fixedRoot sys1 demoUnsegRomTrace] ∧
        vkDig1 = packDigest8V05 (_root_.AddressV05.blake3Pure vk0) := by
    intro vkd d0 d1 hvkd hd0 hd1
    let k0 : Key := demoKeyWithDigest demoPinnedBalancedParams vkd d0
    let sys0 : System Goldilocks Digest := demoSysOf demoPinnedBalancedParams d0
    have hsys0 : k0.toPinnedSystem = some sys0 := by
      simp [Wire.Key.toPinnedSystem, Wire.Key.buildSystem, k0, demoKeyWithDigest, sys0,
        demoSysOf, demoSysBase, demoPinnedBalancedParams]
    have hwire0 : k0.wireOk = true :=
      (demoKeyWithDigest_wireOk demoPinnedBalancedParams vkd d0).trans (by decide +kernel)
    have hchk0 : k0.check = true := by
      have htr0 : k0.trailerOk = true :=
        (demoKeyWithDigest_trailerOk demoPinnedBalancedParams vkd d0).trans (by decide +kernel)
      have hp0 : demoPinnedBalancedParams.ok = true := by decide +kernel
      have hlb0 : demoPinnedBalancedParams.logBlowup = 4 := rfl
      unfold Wire.Key.check
      rw [htr0]
      simp only [k0, demoKeyWithDigest, hp0, hlb0, hvkd,
        demoCircuit_validate_lb4, beq_self_eq_true, Bool.and_self]
    have hdec0 : decodeKey (encodeKey k0) = some k0 :=
      Wire.decodeKey_encodeKey k0 (Wire.Key.wireOk_spec hwire0) hchk0
    have hnoUnpin0 : k0.toSystem = none := by
      simp [Wire.Key.toSystem, k0, demoKeyWithDigest, demoPinnedBalancedParams]
    have hkeyOk0 : Pinned.keyOk k0 = false :=
      demoKeyWithDigest_keyOk_false_of_lb4 demoPinnedBalancedParams vkd d0 rfl
    have hunseg0 : Pinned.keyHasUnsegmentedRom k0 = true :=
      (demoKeyWithDigest_keyHasUnsegmentedRom demoPinnedBalancedParams vkd d0).trans (by decide +kernel)
    have hT0 : KeyChecks.fixedTraceOk sys0 demoUnsegRomTrace = true :=
      (demoSysOf_fixedTraceOk demoPinnedBalancedParams d0).trans (by decide +kernel)
    have hpinSys0 : KeyChecks.pinnedSysOk demoPinnedBalancedProfile .balanced sys0 false true = true :=
      (demoSysOf_pinnedSysOk demoPinnedBalancedProfile .balanced demoPinnedBalancedParams d0).trans
        (by decide +kernel)
    have hpinGate0 : KeyChecks.pinnedGateOk demoPinnedBalancedProfile sys0 = true :=
      (demoSysOf_pinnedGateOk demoPinnedBalancedProfile demoPinnedBalancedParams d0).trans
        (by decide +kernel)
    have hroot0 : k0.preprocessedCommit = some #[FixedKeygen.fixedRoot sys0 demoUnsegRomTrace] := by
      change some #[d0] = some #[FixedKeygen.fixedRoot (demoSysOf demoPinnedBalancedParams d0) demoUnsegRomTrace]
      rw [demoSysOf_fixedRoot, hd0]
    have hkc0 : demoPinnedBalancedProfile.keyChecksPinnedImported .balanced (encodeKey k0)
        demoUnsegRomTrace false true = true := by
      unfold Profile.keyChecksPinnedImported
      simp only [hdec0, hsys0, hwire0, hchk0, hT0, hroot0, decide_true,
        hpinSys0, hpinGate0, Bool.and_self]
    -- Terminal unpinned `balanced` outer key
    let k1 : Key := demoKeyWithDigest demoTerminalBalancedParams vkd d1
    let sys1 : System Goldilocks Digest := demoSysOfUnpinned demoTerminalBalancedParams d1
    have hsys1 : k1.toSystem = some sys1 := by
      simp [Wire.Key.toSystem, Wire.Key.buildSystem, k1, demoKeyWithDigest, sys1,
        demoSysOfUnpinned, demoSysBaseUnpinned, demoTerminalBalancedParams]
    have hwire1 : k1.wireOk = true :=
      (demoKeyWithDigest_wireOk demoTerminalBalancedParams vkd d1).trans (by decide +kernel)
    have hchk1 : k1.check = true := by
      have htr1 : k1.trailerOk = true :=
        (demoKeyWithDigest_trailerOk demoTerminalBalancedParams vkd d1).trans (by decide +kernel)
      have hp1 : demoTerminalBalancedParams.ok = true := by decide +kernel
      have hlb1 : demoTerminalBalancedParams.logBlowup = 4 := rfl
      unfold Wire.Key.check
      rw [htr1]
      simp only [k1, demoKeyWithDigest, hp1, hlb1, hvkd,
        demoCircuit_validate_lb4, beq_self_eq_true, Bool.and_self]
    have hdec1 : decodeKey (encodeKey k1) = some k1 :=
      Wire.decodeKey_encodeKey k1 (Wire.Key.wireOk_spec hwire1) hchk1
    have hT1 : KeyChecks.fixedTraceOk sys1 demoUnsegRomTrace = true :=
      (demoSysOfUnpinned_fixedTraceOk demoTerminalBalancedParams d1).trans (by decide +kernel)
    have hroot1 : k1.preprocessedCommit = some #[FixedKeygen.fixedRoot sys1 demoUnsegRomTrace] := by
      change some #[d1] = some #[FixedKeygen.fixedRoot (demoSysOfUnpinned demoTerminalBalancedParams d1) demoUnsegRomTrace]
      rw [demoSysOfUnpinned_fixedRoot, hd1]
    have hk1 : outerTiling2KeyCheckPinnedVk false true "balanced" (encodeKey k1) = true := by
      unfold outerTiling2KeyCheckPinnedVk outerTiling2Profile outerProfile outerPreset
      simp only [hdec1, hsys1, hwire1, hchk1, Option.map_some]
      have h1 : KeyChecks.oneShardSysOk
          { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
            listSize := Preset.balanced.listBound, zk := false,
            statementChecks := false, rejectInactivePreprocessed := true }
          .balanced sys1 false true = true :=
        (demoSysOfUnpinned_oneShardSysOk
          { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
            listSize := Preset.balanced.listBound, zk := false,
            statementChecks := false, rejectInactivePreprocessed := true }
          .balanced demoTerminalBalancedParams d1).trans (by decide +kernel)
      have h2 : KeyChecks.oneShardGateOk
          { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
            listSize := Preset.balanced.listBound, zk := false,
            statementChecks := false, rejectInactivePreprocessed := true } sys1 = true :=
        (demoSysOfUnpinned_oneShardGateOk
          { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
            listSize := Preset.balanced.listBound, zk := false,
            statementChecks := false, rejectInactivePreprocessed := true }
          demoTerminalBalancedParams d1).trans (by decide +kernel)
      have h3 : pinnedFixedMetaOk sys1 (some #[d1]) = true :=
        (demoSysOfUnpinned_pinnedFixedMetaOk demoTerminalBalancedParams d1).trans (by decide +kernel)
      simp only [h1, h2, k1, demoKeyWithDigest, h3, Bool.and_self]
    exact ⟨demoPinnedBalancedProfile, encodeKey k0, k0, sys0, encodeKey k1, k1, sys1,
      packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey k0)),
      rfl, hdec0, hsys0, hnoUnpin0, hkeyOk0, hunseg0, rfl, rfl, rfl,
      hpinSys0, hpinGate0, hkc0, hdec1, hsys1, hk1, hT1, hroot1, rfl⟩
  exact helper
    (Wire.vkDigestOf #[demoUnsegRomCircuit] demoCircuitUserMax)
    (FixedKeygen.fixedRoot (demoSysBase demoPinnedBalancedParams) demoUnsegRomTrace)
    (FixedKeygen.fixedRoot (demoSysBaseUnpinned demoTerminalBalancedParams) demoUnsegRomTrace)
    rfl rfl rfl

/-- **Concrete `ultraZk` (`L = 10`, `stage1Pinning = true`) pinned intermediate outer-hop key
non-vacuity witness:** proves CertiFRI's `keyChecksPinnedImported .ultraZk` ALSO passes on an
unsegmented-ROM intermediate key that fails `Pinned.keyOk` and has `Pinned.keyHasUnsegmentedRom = true`. -/
theorem demoPinnedUltraZk_key_nonvacuity :
    ∃ (P0 : Profile) (vk0 : ByteArray) (k0 : Key) (sys0 : System Goldilocks Digest),
      narrowPinnedIntermediateProfile false true 2 2 "compact" = some P0 ∧
      decodeKey vk0 = some k0 ∧
      k0.toPinnedSystem = some sys0 ∧
      k0.toSystem = none ∧
      Pinned.keyOk k0 = false ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧
      KeyChecks.pinnedSysOk P0 .ultraZk sys0 false true = true ∧
      KeyChecks.pinnedGateOk P0 sys0 = true ∧
      P0.keyChecksPinnedImported .ultraZk vk0 demoUnsegRomTrace false true = true := by
  let helper : ∀ (vkd d0 : Digest),
      vkd = Wire.vkDigestOf #[demoUnsegRomCircuit] demoCircuitUserMax →
      d0 = FixedKeygen.fixedRoot (demoSysBase demoPinnedUltraZkParams) demoUnsegRomTrace →
      ∃ (P0 : Profile) (vk0 : ByteArray) (k0 : Key) (sys0 : System Goldilocks Digest),
        narrowPinnedIntermediateProfile false true 2 2 "compact" = some P0 ∧
        decodeKey vk0 = some k0 ∧
        k0.toPinnedSystem = some sys0 ∧
        k0.toSystem = none ∧
        Pinned.keyOk k0 = false ∧
        Pinned.keyHasUnsegmentedRom k0 = true ∧
        KeyChecks.pinnedSysOk P0 .ultraZk sys0 false true = true ∧
        KeyChecks.pinnedGateOk P0 sys0 = true ∧
        P0.keyChecksPinnedImported .ultraZk vk0 demoUnsegRomTrace false true = true := by
    intro vkd d0 hvkd hd0
    let k0 : Key := demoKeyWithDigest demoPinnedUltraZkParams vkd d0
    let sys0 : System Goldilocks Digest := demoSysOf demoPinnedUltraZkParams d0
    have hsys0 : k0.toPinnedSystem = some sys0 := by
      simp [Wire.Key.toPinnedSystem, Wire.Key.buildSystem, k0, demoKeyWithDigest, sys0,
        demoSysOf, demoSysBase, demoPinnedUltraZkParams]
    have hwire0 : k0.wireOk = true :=
      (demoKeyWithDigest_wireOk demoPinnedUltraZkParams vkd d0).trans (by decide +kernel)
    have hchk0 : k0.check = true := by
      have htr0 : k0.trailerOk = true :=
        (demoKeyWithDigest_trailerOk demoPinnedUltraZkParams vkd d0).trans (by decide +kernel)
      have hp0 : demoPinnedUltraZkParams.ok = true := by decide +kernel
      have hlb0 : demoPinnedUltraZkParams.logBlowup = 4 := rfl
      unfold Wire.Key.check
      rw [htr0]
      simp only [k0, demoKeyWithDigest, hp0, hlb0, hvkd,
        demoCircuit_validate_lb4, beq_self_eq_true, Bool.and_self]
    have hdec0 : decodeKey (encodeKey k0) = some k0 :=
      Wire.decodeKey_encodeKey k0 (Wire.Key.wireOk_spec hwire0) hchk0
    have hnoUnpin0 : k0.toSystem = none := by
      simp [Wire.Key.toSystem, k0, demoKeyWithDigest, demoPinnedUltraZkParams]
    have hkeyOk0 : Pinned.keyOk k0 = false :=
      demoKeyWithDigest_keyOk_false_of_lb4 demoPinnedUltraZkParams vkd d0 rfl
    have hunseg0 : Pinned.keyHasUnsegmentedRom k0 = true :=
      (demoKeyWithDigest_keyHasUnsegmentedRom demoPinnedUltraZkParams vkd d0).trans (by decide +kernel)
    have hT0 : KeyChecks.fixedTraceOk sys0 demoUnsegRomTrace = true :=
      (demoSysOf_fixedTraceOk demoPinnedUltraZkParams d0).trans (by decide +kernel)
    have hpinSys0 : KeyChecks.pinnedSysOk demoPinnedUltraZkProfile .ultraZk sys0 false true = true :=
      (demoSysOf_pinnedSysOk demoPinnedUltraZkProfile .ultraZk demoPinnedUltraZkParams d0).trans
        (by decide +kernel)
    have hpinGate0 : KeyChecks.pinnedGateOk demoPinnedUltraZkProfile sys0 = true :=
      (demoSysOf_pinnedGateOk demoPinnedUltraZkProfile demoPinnedUltraZkParams d0).trans
        (by decide +kernel)
    have hroot0 : k0.preprocessedCommit = some #[FixedKeygen.fixedRoot sys0 demoUnsegRomTrace] := by
      change some #[d0] = some #[FixedKeygen.fixedRoot (demoSysOf demoPinnedUltraZkParams d0) demoUnsegRomTrace]
      rw [demoSysOf_fixedRoot, hd0]
    have hkc0 : demoPinnedUltraZkProfile.keyChecksPinnedImported .ultraZk (encodeKey k0)
        demoUnsegRomTrace false true = true := by
      unfold Profile.keyChecksPinnedImported
      simp only [hdec0, hsys0, hwire0, hchk0, hT0, hroot0, decide_true,
        hpinSys0, hpinGate0, Bool.and_self]
    exact ⟨demoPinnedUltraZkProfile, encodeKey k0, k0, sys0, rfl, hdec0, hsys0, hnoUnpin0,
      hkeyOk0, hunseg0, hpinSys0, hpinGate0, hkc0⟩
  exact helper
    (Wire.vkDigestOf #[demoUnsegRomCircuit] demoCircuitUserMax)
    (FixedKeygen.fixedRoot (demoSysBase demoPinnedUltraZkParams) demoUnsegRomTrace)
    rfl rfl

/-- **Negative control (18A): `narrowPinnedIntermediateProfile` rejects `"fast"` (`Preset.pinned .fast = false`).** -/
theorem narrowPinnedIntermediateProfile_rejects_fast (balance rejectInactive : Bool)
    (rows lookupRows : Nat) :
    narrowPinnedIntermediateProfile balance rejectInactive rows lookupRows "fast" = none := rfl

/-- **Negative control (18B + ZK-inner-hop impossibility):** `ValidMultiHopSchedule` rejects any
`m = 1` (2-hop) chain placing an unpinned transparent hop OR a hiding `--stark-zk` hop at
intermediate position `0 : Fin 2`! -/
theorem validMultiHopSchedule_2hop_rejects_unpinned_and_zk
    (h1 : ConstructiveNarrowHop) :
    (∀ h0 : NarrowSingleTransparentHop,
      ¬ ValidMultiHopSchedule (m := 1) (Fin.snoc (fun _ : Fin 1 => .singleTransparent h0) h1)) ∧
    (∀ h0 : NarrowMixedStrictTransparentHop,
      ¬ ValidMultiHopSchedule (m := 1) (Fin.snoc (fun _ : Fin 1 => .mixedStrictTransparent h0) h1)) ∧
    (∀ h0 : NarrowSingleZkPinnedVkHop,
      ¬ ValidMultiHopSchedule (m := 1) (Fin.snoc (fun _ : Fin 1 => .singleZkPinnedVk h0) h1)) ∧
    (∀ h0 : NarrowMixedStrictZkPinnedVkHop,
      ¬ ValidMultiHopSchedule (m := 1) (Fin.snoc (fun _ : Fin 1 => .mixedStrictZkPinnedVk h0) h1)) := by
  refine ⟨fun h0 hS => ?_, fun h0 hS => ?_, fun h0 hS => ?_, fun h0 hS => ?_⟩
  · have := hS 0; simp [ConstructiveNarrowHop.isPinned] at this
  · have := hS 0; simp [ConstructiveNarrowHop.isPinned] at this
  · have := hS 0; simp [ConstructiveNarrowHop.isPinned] at this
  · have := hS 0; simp [ConstructiveNarrowHop.isPinned] at this

/-- **Concrete `m = 1` (2-hop) chained `ConstructiveNarrowHop` inhabitation witness
(pinned `balanced`/`ultraZk` intermediate hop + terminal transparent OR `--stark-zk` hop):**
proves a genuine 2-hop chained `ConstructiveNarrowHop` schedule with explicit `blake3Pure` VK-hash
chaining is inhabited (`Nonempty`), satisfies `ValidMultiHopSchedule`, constructively yields
`Nonempty (∀ i : Fin 2, ConstructiveNarrowHop.Bound (hops i))`, and satisfies
`multiHopNarrowMirror_chain_pinnedWeak_of_fuel64` (with `i = 0` using inner binary segmented-ROM
and `i = 1` using 1-shard pinned multi-arity `PinnedMultiArityOuterAccepted`)! -/
theorem constructive_2hop_chained_inhabitation_witness
    (h0 : NarrowSinglePinnedHop) (h1 : ConstructiveNarrowHop)
    (innerVk innerClaims : ByteArray)
    (hopOut : Fin 2 → ByteArray × ByteArray)
    (R0 : Tiling2RootSpec h0.LO.base) (R1 : Tiling2RootSpec h1.base)
    (hcb0Size : innerClaims.size < 2 ^ 35)
    (hcb1Size : (hopOut 0).1.size < 2 ^ 35)
    (hR0name : R0.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hR1name : R1.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hR0args : R0.args =
      [IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure innerVk)),
       IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure innerClaims))])
    (hR1args : R1.args =
      [IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure h0.vkBytes)),
       IxVM.Refinement.digest8Value (packDigest8V05 (_root_.AddressV05.blake3Pure (hopOut 0).1))])
    (hcl0 : batchClaimsFp ((ConstructiveNarrowHop.singlePinnedMultiArity h0).preambleOf (hopOut 0)) =
      requestClaimRows h0.LO.base.S h0.LO.base.idOf R0.root)
    (hcl1 : batchClaimsFp (h1.preambleOf (hopOut 1)) =
      requestClaimRows h1.base.S h1.base.idOf R1.root) :
    let hops : Fin 2 → ConstructiveNarrowHop :=
      Fin.snoc (fun _ : Fin 1 => .singlePinnedMultiArity h0) h1
    let vkDig : Fin 2 → Digest8 :=
      Fin.snoc (fun _ : Fin 1 => packDigest8V05 (_root_.AddressV05.blake3Pure innerVk))
        (packDigest8V05 (_root_.AddressV05.blake3Pure h0.vkBytes))
    let cb : Fin 2 → ByteArray := Fin.snoc (fun _ : Fin 1 => innerClaims) (hopOut 0).1
    Nonempty (Σ' (R : (i : Fin 2) → Tiling2RootSpec (hops i).base),
      ValidMultiHopSchedule hops ∧
      NarrowHopChainValid hops innerVk innerClaims hopOut vkDig cb R ∧
      (∀ i : Fin 2, Nonempty (ConstructiveNarrowHop.Bound (hops i))) ∧
      (∀ (fuels : Fin 2 → Nat),
        MultiHopNarrowMirrorFHolds fuels (fun i => (hops i).base)
          (fun i => (hops i).preambleOf (hopOut i)) →
        (∀ i : Fin 2, i.val = 0 → fuels i ≤ 64) →
        (∀ (i : Fin 2) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
          packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i →
          verifyMultiStarkProofPureF (fuels i) sd cd
            (WireBridge.ofBytes kb.data.toList)
            (WireBridge.ofBytes (cb i).data.toList)
            (WireBridge.ofBytes pb.data.toList) = 1 →
          if decide (i.val ≠ 0) then
            PinnedMultiArityOuterAccepted kb (cb i) pb
          else
            VerifierEntries.streamsFit
              (WireBridge.ofBytes kb.data.toList)
              (WireBridge.ofBytes (cb i).data.toList)
              (WireBridge.ofBytes pb.data.toList) = true ∧
            WireBridge.claimsAtMostOneOk
              (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
              (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧
            ∃ key : Key, decodeKey kb = some key ∧ Pinned.keyOk key = true ∧
              Pinned.keyHasUnsegmentedRom key = false ∧
              WireBridge.keyRowWeightsMirrorOk key = true ∧
              FixedTables.programKeyBoundsOk kb = true) →
        (∀ i : Fin 2, ∃ (kb pb : ByteArray),
          packDigest8V05 (_root_.AddressV05.blake3Pure kb) = vkDig i ∧
          NarrowHopVerifierAccepted (decide (i.val ≠ 0)) kb (cb i) pb) ∨
        (∃ (i : Fin 2) (cb' : ByteArray),
          cb' ≠ cb i ∧ _root_.AddressV05.blake3Pure cb' = _root_.AddressV05.blake3Pure (cb i)))) := by
  intro hops vkDig cb
  have hSched : ValidMultiHopSchedule hops := validMultiHopSchedule_snoc _ (fun _ => rfl) _
  have hH0 : hops 0 = .singlePinnedMultiArity h0 := rfl
  have hH1 : hops 1 = h1 := rfl
  have hV0 : vkDig 0 = packDigest8V05 (_root_.AddressV05.blake3Pure innerVk) := rfl
  have hV1 : vkDig 1 = packDigest8V05 (_root_.AddressV05.blake3Pure h0.vkBytes) := rfl
  have hC0 : cb 0 = innerClaims := rfl
  have hC1 : cb 1 = (hopOut 0).1 := rfl
  let R : (i : Fin 2) → Tiling2RootSpec (hops i).base := fun i =>
    match i with
    | ⟨0, _⟩ => R0
    | ⟨1, _⟩ => R1
  have hChainValid : NarrowHopChainValid hops innerVk innerClaims hopOut vkDig cb R := by
    refine ⟨hSched, hV0, hC0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.eq_zero i; subst hi
      exact hV1
    · intro i
      have hi : i = 0 := Fin.eq_zero i; subst hi
      exact hC1
    · intro i
      match i with
      | ⟨0, _⟩ => exact hcb0Size
      | ⟨1, _⟩ => exact hcb1Size
    · intro i
      match i with
      | ⟨0, _⟩ => exact hR0name
      | ⟨1, _⟩ => exact hR1name
    · intro i
      match i with
      | ⟨0, _⟩ => exact hR0args
      | ⟨1, _⟩ => exact hR1args
    · intro i
      match i with
      | ⟨0, _⟩ => exact hcl0
      | ⟨1, _⟩ => exact hcl1
  exact ⟨⟨R, hSched, hChainValid, fun i => ConstructiveNarrowHop.toBound (hops i),
    fun _fuels hMir hfuel0 hClose => narrowHopChain_sound_pinnedWeak_of_fuel64 hChainValid hMir hfuel0 hClose⟩⟩

end NonVacuityWitnesses

/-! ## Section 5: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_lenient

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_pinnedWeak_of_fuel64

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_innerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_innerRoot

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.prob_runFinComp_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_runFinComp_extract

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.prob_multiHopJoint_hop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_multiHopJoint_hop_le

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.prob_multiHopJoint_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_multiHopJoint_union_le

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_singleTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_singleTransparent

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_mixedStrictTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_mixedStrictTransparent

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_singleZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_singleZkPinnedVk

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_singlePinnedMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_singlePinnedMultiArity

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_mixedStrictPinnedMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_mixedStrictPinnedMultiArity

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.narrowHopChain_sound_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrowHopChain_sound_lenient

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.narrowHopChain_sound_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrowHopChain_sound_pinnedWeak_of_fuel64

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.demoPinnedBalanced_2hop_key_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms demoPinnedBalanced_2hop_key_nonvacuity

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.demoPinnedUltraZk_key_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms demoPinnedUltraZk_key_nonvacuity

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopE2E.constructive_2hop_chained_inhabitation_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constructive_2hop_chained_inhabitation_witness

end AxiomFences

end Refine.EndToEnd.ConstructiveMultiHopE2E
