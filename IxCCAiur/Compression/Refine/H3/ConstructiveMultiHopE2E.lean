import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines

/-!
# Constructive, Bridge-Free Arbitrary `k`-Hop (`k = 4` & RC2 `MAX_AIUR_HOPS = 8`) `LeanTiling2V1` Multi-Hop Outer Compression → Compiled IxVM E2E (`Refine.H3.ConstructiveMultiHopE2E`)

Eliminates `OuterTiling2{Single,Mixed}MirrorBridge` across **arbitrary `k`-hop** (and concretely
instantiated at `4`-hop AND RC2's `maxAiurHops = 8`) `LeanTiling2V1` multi-hop outer compression
chains for `MultiStark.StarkShrinkNarrow.recursionProgram`, composing Wave 8A (`OuterTiling2Sound`
claimed `ObsFn` + `FieldArgsBoundedOn (2 ^ 39)`), Wave 8B (`StarkShrinkNarrowRefines` refinement of
`Blake3Narrow` + `PcsMultiArity` + `StarkVerifierOuterHop` → `verifyMultiStarkProofPureF`), and
Wave 8C (`OuterTiling2NarrowMirrorLenientHolds` / `outerTiling2{Single,Mixed}SourceObsHolds_to_narrow_lenient`)
over **ONE shared lazily sampled `ByteAns` random oracle** down to compiled `IxVM` leaves in
`VSet.{u}`:

1. **Section 1 — RC2 Hop Constants & Deterministic `k`-Hop `HopPin` Chain Soundness:**
   - `compactFourHops = 4` and RC2's `maxAiurHops = 8` (`MAX_AIUR_HOPS`);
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
     pinned-VK `--stark-zk` final-hop RC2 chains!) with constructive soundness discharges.

4. **Section 4 — Arbitrary `k`-Hop, 4-Hop, and RC2 8-Hop (`maxAiurHops = 8`) Bridge-Free 3-Stage E2E Headlines:**
   - Arbitrary `k`-hop (`k : ℕ`): transparent Option C, transparent Option B strict, pinned-VK ZK
     Option C, pinned-VK ZK Option B strict, and heterogeneous multi-mode chains (all achieving
     `123`-bit combined-work sum / `122`-bit max-work + `∑ κ` with ZERO `MirrorBridge` hypothesis);
   - Concrete `4`-hop (`compactFourHops = 4`) and RC2 `8`-hop (`maxAiurHops = 8`) specializations
     across all 5 families.

5. **Section 5 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
   Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `axiom`,
   zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.H3.ConstructiveMultiHopE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.VerifyBytesCompactSingle
open CertiFri.P3.VerifyBytesZkKeyed CertiFri.P3.VerifyBytesZkSingleSound
open CertiFri.P3.VerifyBytesZkSingleKeyed CertiFri.P3.CompactZkTransfer
open CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open CertiFri.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8)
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
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields8B)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer (RecursionEntryMirrorLenient knownClaims_of_lenient)
open Refine.H3.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.H3.CompiledIxVMAggrE2E
open Refine.H3.CompiledIxVMOuterE2E

universe u

/-! ## Section 1: RC2 Hop Constants & Deterministic `k`-Hop Narrow-Mirror Chain Soundness -/

section DeterministicMultiHopChain

/-- Standard 4-hop compact `LeanTiling2V1` outer shrinker depth. -/
def compactFourHops : ℕ := 4

/-- RC2 maximum supported Aiur STARK shrinker hop count (`MAX_AIUR_HOPS = 8` in
`crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def maxAiurHops : ℕ := 8

/-- **Multi-hop constructive narrow-mirror predicate:** every hop `i : Fin k` in a `k`-hop
`LeanTiling2V1` outer chain satisfies `OuterTiling2NarrowMirrorLenientHolds (bases i) (pres i)`
with ZERO external `MirrorBridge` hypothesis. -/
def MultiHopNarrowMirrorHolds {k : ℕ}
    (bases : Fin k → Tiling2ExportBase)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, OuterTiling2NarrowMirrorLenientHolds (bases i) (pres i)

/-- **Deterministic `k`-hop `HopPin` lenient mirror chain soundness:**
Given `MultiHopNarrowMirrorHolds bases pres`, a chain of pinned stage VK digests
`vkDig : Fin k → Digest8`, known stage claims `cb : Fin k → ByteArray` (`(cb i).size < 2 ^ 35`),
and per-hop `Tiling2RootSpec`s at `MultiStark::verify_multi_stark_proof` carrying
`[digestValue (vkDig i), digestValue (packDigest8 (blake3Pure (cb i)))]`:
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
      [IxVM.Refinement.digestValue (vkDig i),
       IxVM.Refinement.digestValue (packDigest8 (_root_.Address.blake3Pure (cb i)))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root) :
    (∀ i : Fin k,
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        packDigest8 (_root_.Address.blake3Pure kb) = vkDig i ∧
        digest8OfWords sd = vkDig i ∧
        digest8OfWords cd = packDigest8 (_root_.Address.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.Address.blake3Pure cb' = _root_.Address.blake3Pure (cb i)) := by
  by_cases hCol : ∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.Address.blake3Pure cb' = _root_.Address.blake3Pure (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases knownClaims_of_lenient
      (hChain i (vkDig i) (packDigest8 (_root_.Address.blake3Pure (cb i))) (R i)
        (hRname i) (hRargs i) (hclaims i))
      (cb i) (hcbSize i) rfl with hAcc | ⟨cb', hne, hdig⟩
    · exact hAcc
    · exact absurd ⟨i, cb', hne, hdig⟩ hCol

/-- **Deterministic `k`-hop fuel-64 upgrade to CertiFRI's weak pinned verifier:**
Under per-hop `fuel ≤ 64`, `VerifierEntries.streamsFit`, `claimsAtMostOneOk`, `decodeKey`,
`Pinned.keyOk`, and `FixedTables.programKeyBoundsOk`, either **every** hop `i : Fin k` has
`(kb_i, pb_i)` accepted by `Pinned.verifyBatchBytesPinnedWeak kb_i (cb i) pb_i = true` at
`BLAKE3(kb_i) = vkDig i`, or some hop `i : Fin k` exhibits a concrete 256-bit BLAKE3 collision! -/
theorem multiHopNarrowMirror_chain_pinnedWeak_of_fuel64 {k : ℕ}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : MultiHopNarrowMirrorHolds bases pres)
    (vkDig : Fin k → Digest8) (cb : Fin k → ByteArray)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digestValue (vkDig i),
       IxVM.Refinement.digestValue (packDigest8 (_root_.Address.blake3Pure (cb i)))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root)
    (hClose : ∀ (i : Fin k) (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      packDigest8 (_root_.Address.blake3Pure kb) = vkDig i →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      fuel ≤ 64 ∧
      VerifierEntries.streamsFit
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = true ∧
      WireBridge.claimsAtMostOneOk
        (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
        (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧
      ∃ key : Key, decodeKey kb = some key ∧ Pinned.keyOk key = true ∧
        FixedTables.programKeyBoundsOk kb = true) :
    (∀ i : Fin k, ∃ (kb pb : ByteArray),
      packDigest8 (_root_.Address.blake3Pure kb) = vkDig i ∧
      Pinned.verifyBatchBytesPinnedWeak kb (cb i) pb = true) ∨
    (∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.Address.blake3Pure cb' = _root_.Address.blake3Pure (cb i)) := by
  by_cases hCol : ∃ (i : Fin k) (cb' : ByteArray),
      cb' ≠ cb i ∧ _root_.Address.blake3Pure cb' = _root_.Address.blake3Pure (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64
      (hChain i) (R i) (hRname i) (hRargs i) (hclaims i)
      (cb i) (hcbSize i) rfl (hClose i) with hWeak | ⟨cb', hne, hdig⟩
    · exact hWeak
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
    (hRargs : R₀.args = [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b])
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

/-! ## Section 3: Constructive, Bridge-Free Per-Hop Narrow Packages (4 Modes + Unified Heterogeneous Hop) -/

section ConstructiveNarrowHops

/-- **Constructive Option C (`SingleCircuit`, transparent, unguarded) narrow hop** for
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

/-- **Unified constructive narrow-tiling hop (`ConstructiveNarrowHop`):** allows each hop `i : Fin k`
of an arbitrary `k`-hop outer chain to independently select ANY of the 4 constructive bridge-free
`LeanTiling2V1` modes (transparent or pinned-VK `--stark-zk`, Option C `SingleCircuit` or Option B
strict `MixedCompact`). In particular, this directly captures RC2's mixed `(k - 1)`-transparent +
`1`-hiding-ZK shrinker pipelines! -/
inductive ConstructiveNarrowHop where
  | singleTransparent (h : NarrowSingleTransparentHop)
  | mixedStrictTransparent (h : NarrowMixedStrictTransparentHop)
  | singleZkPinnedVk (h : NarrowSingleZkPinnedVkHop)
  | mixedStrictZkPinnedVk (h : NarrowMixedStrictZkPinnedVkHop)

namespace ConstructiveNarrowHop

def base : ConstructiveNarrowHop → Tiling2ExportBase
  | .singleTransparent h => h.LO.base
  | .mixedStrictTransparent h => h.LO.base
  | .singleZkPinnedVk h => h.LO.base
  | .mixedStrictZkPinnedVk h => h.LO.base

def AttO : ConstructiveNarrowHop → Type
  | .singleTransparent _ =>
      Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .mixedStrictTransparent _ =>
      Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .singleZkPinnedVk _ => Digest × ZkSingleAttempt
  | .mixedStrictZkPinnedVk _ => Digest × ZkSingleAttempt

def preambleOf : ConstructiveNarrowHop → ByteArray × ByteArray → BatchPreamble Goldilocks Digest
  | .singleTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .singleZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble

noncomputable def setupQueries : ConstructiveNarrowHop → ℕ
  | .singleTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .singleZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T

noncomputable def verifyQueries : ConstructiveNarrowHop → ℕ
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
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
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
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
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
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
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
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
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
  | singleTransparent h => exact toBound_singleTransparent h
  | mixedStrictTransparent h => exact toBound_mixedStrictTransparent h
  | singleZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_singleZkPinnedVk h
    exact hb
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_mixedStrictZkPinnedVk h
    exact hb

end ConstructiveNarrowHop

end ConstructiveNarrowHops

/-! ## Section 4: Master Arbitrary-`k`-Hop, 4-Hop, and RC2 8-Hop (`maxAiurHops = 8`) Bridge-Free 3-Stage E2E Headlines -/

section MultiHopE2EHeadlines

/-- **Shared-oracle `(m + 1)`-hop transparent `LeanTiling2V1` + compiled-IxVM-in-Aggr `VSet.{u}`
122–123-bit E2E conclusion** (`workO / 2^124 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 122`-bit
max), with ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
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
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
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
          (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **Shared-oracle `(m + 1)`-hop heterogeneous (transparent + pinned-VK `--stark-zk`, Options B & C)
`LeanTiling2V1` + compiled-IxVM-in-Aggr `VSet.{u}` 122–123-bit E2E conclusion**
(`workO / 2^123.7 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 122`-bit max), with ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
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
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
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
          (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **Master Arbitrary `(m + 1)`-Hop Transparent All-`LeanTiling2V1` Core Combinator:**
Given `m + 1` transparent constructive narrow hops (`∀ i, (hops i).isTransparent = true`),
composes all `m + 1` outer hops and the inner compiled-IxVM-in-aggregation 2-key PCD tree over ONE
shared `ByteAns` random oracle with `124`-bit outer sum + `123`-bit inner (`≤ 123`-bit sum /
`≤ 122`-bit max + `∑ κ`) and ZERO `MirrorBridge` hypothesis! -/
private theorem compiled_ixvm_multihop_transparent_core_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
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
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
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
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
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
        0 = true)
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
  refine ⟨hMod, hpinF, hclV, hchkV, specs, vA, hvA, vV, hvV,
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
    have hW_j := multiHopOuterAdv_queryCost_v6Single j hNS_QB specs hWO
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
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : Digest × Digest) (a : A),
      ¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
          (fun i => (hops i).preambleOf (hopOut i (kAV, a))) →
      ∃ j : Fin (m + 1), ¬ (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a hNot
    by_contra hAll
    apply hNot
    intro j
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
          (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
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
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _) id⟩) _ _
  have hUnion :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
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

/-- **Master Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) `LeanTiling2V1` Core Combinator:**
Every hop `i : Fin (m + 1)` independently chooses ANY of the 4 constructive bridge-free modes
(including RC2's real-world `(m)` transparent narrow hops + `1` pinned-VK `--stark-zk` final hop!),
delivering `≤ workO / 2 ^ 123.7 + workI / 2 ^ 123 + ∑ κ` (`≤ 123`-bit sum / `≤ 122`-bit max + `∑ κ`)
over ONE shared `ByteAns` random oracle with ZERO `MirrorBridge` hypothesis! -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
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
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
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
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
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
        0 = true)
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
  refine ⟨hMod, hpinF, hclV, hchkV, specs, vA, hvA, vV, hvV,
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
    have hW_j := multiHopOuterAdv_queryCost_v6Single j hNS_QB specs hWO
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
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : Digest × Digest) (a : A),
      ¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
          (fun i => (hops i).preambleOf (hopOut i (kAV, a))) →
      ∃ j : Fin (m + 1), ¬ (specs j).OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a hNot
    by_contra hAll
    apply hNot
    intro j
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
          (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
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
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _) id⟩) _ _
  have hUnion :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopNarrowMirrorHolds (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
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
  {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    false partialEvalTargeted true true = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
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
  (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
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
      0 = true)
  (s₀ : Digest)

include hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
  hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** ZERO `MirrorBridge` hypothesis! -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim
      (fun i => .singleTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_transparent_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
    (fun i => .singleTransparent (hops i)) (fun _ => rfl)
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, STRICT UNGUARDED) Constructive
Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** ZERO `MirrorBridge` hypothesis! -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim
      (fun i => .mixedStrictTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_transparent_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
    (fun i => .mixedStrictTransparent (hops i)) (fun _ => rfl)
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, UNGUARDED)
Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** ZERO `MirrorBridge`
hypothesis, plus per-hop `outerProfile true` acceptance witness! -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → NarrowSingleZkPinnedVkHop) :
    (∀ i : Fin (m + 1), ∃ Pf, outerProfile true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim
      (fun i => .singleZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  And.intro
    (fun i : Fin (m + 1) =>
      let ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_singleZkPinnedVk (hops i)
      ⟨Pf, hP, hv⟩)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
      hΩ (sem := sem) (batchClaim := batchClaim)
      (fun i => .singleZkPinnedVk (hops i))
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT
UNGUARDED) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`122–123` bits):** ZERO
`MirrorBridge` hypothesis, plus per-hop `outerProfileStrict true` acceptance witness! -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → NarrowMixedStrictZkPinnedVkHop) :
    (∀ i : Fin (m + 1), ∃ Pf, outerProfileStrict true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim
      (fun i => .mixedStrictZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  And.intro
    (fun i : Fin (m + 1) =>
      let ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk (hops i)
      ⟨Pf, hP, hv⟩)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
      hΩ (sem := sem) (batchClaim := batchClaim)
      (fun i => .mixedStrictZkPinnedVk (hops i))
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀)

/-! ### Concrete 4-Hop (`compactFourHops = 4`) Constructive Bridge-Free Headlines -/

/-- **4-Hop Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 3)
      (fun i => .singleTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **4-Hop Transparent Option B (`MixedCompact`, STRICT UNGUARDED) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 3)
      (fun i => .mixedStrictTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **4-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → NarrowSingleZkPinnedVkHop) :
    (∀ i : Fin compactFourHops, ∃ Pf, outerProfile true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      (fun i => .singleZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **4-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT UNGUARDED) Constructive
Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → NarrowMixedStrictZkPinnedVkHop) :
    (∀ i : Fin compactFourHops, ∃ Pf, outerProfileStrict true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      (fun i => .mixedStrictZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **4-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive
Bridge-Free E2E.** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop) :
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 3)
      hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hops hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ### Concrete RC2 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Constructive Bridge-Free Headlines -/

/-- **RC2 8-Hop (`maxAiurHops = 8`) Transparent Option C (`SingleCircuit`, UNGUARDED) Constructive
Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → NarrowSingleTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 7)
      (fun i => .singleTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **RC2 8-Hop (`maxAiurHops = 8`) Transparent Option B (`MixedCompact`, STRICT UNGUARDED)
Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → NarrowMixedStrictTransparentHop) :
    MultiHopTransparentVSetConclusion hΩ sem batchClaim (m := 7)
      (fun i => .mixedStrictTransparent (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **RC2 8-Hop (`maxAiurHops = 8`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`,
UNGUARDED) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → NarrowSingleZkPinnedVkHop) :
    (∀ i : Fin maxAiurHops, ∃ Pf, outerProfile true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      (fun i => .singleZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **RC2 8-Hop (`maxAiurHops = 8`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, STRICT
UNGUARDED) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → NarrowMixedStrictZkPinnedVkHop) :
    (∀ i : Fin maxAiurHops, ∃ Pf, outerProfileStrict true (hops i).profile = some Pf ∧
      Pf.verifyCompactZkBytes (hops i).vkBytes (hops i).claims (hops i).proof = true) ∧
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      (fun i => .mixedStrictZkPinnedVk (hops i)) sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops

/-- **RC2 8-Hop (`maxAiurHops = 8`) Heterogeneous (e.g. 7 Transparent Narrow Hops + 1 Pinned-VK
`--stark-zk` Final Hop, Options B & C) Constructive Bridge-Free E2E.** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop) :
    MultiHopHeterogeneousVSetConclusion hΩ sem batchClaim (m := 7)
      hops sourceA entryA kA TA sysA rowCap l
      certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap
    hΩ (sem := sem) (batchClaim := batchClaim) hops hdecA hchkA hsA linkA unitA hEntryA
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

end HomogeneousMultiHop

end MultiHopE2EHeadlines

/-! ## Section 5: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_lenient

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_pinnedWeak_of_fuel64

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.multiHopNarrowMirror_chain_innerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopNarrowMirror_chain_innerRoot

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.prob_runFinComp_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_runFinComp_extract

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.prob_multiHopJoint_hop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_multiHopJoint_hop_le

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.prob_multiHopJoint_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_multiHopJoint_union_le

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_singleTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_singleTransparent

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_mixedStrictTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_mixedStrictTransparent

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_singleZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_singleZkPinnedVk

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.ConstructiveNarrowHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstructiveNarrowHop.toBound

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.H3.ConstructiveMultiHopE2E
