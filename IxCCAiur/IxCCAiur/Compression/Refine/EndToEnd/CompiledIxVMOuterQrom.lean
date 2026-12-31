import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledPcd
import Ix.Cert.Security.SecurityAudit
import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.EndToEnd
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFull
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Qrom64
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFixed

/-!
# Post-Quantum Standard-QRO Multi-Circuit E2E Soundness: EP1 Outer STARK, Compiled Aggregator
(`Catalog` / `DynamicLink` / `LinkedCheckEnv`), Compiled `IxVM`, and `Frontend`
(`Refine.EndToEnd.CompiledIxVMOuterQrom`)

Lifts Ix's post-quantum standard-QRO soundness beyond `Frontend → IxVM` (`Refine.EndToEnd.CompiledIxVMQrom`)
to **single-shared-quantum-oracle multi-circuit E2E composition** over ONE finite ideal-sponge +
Merkle quantum random oracle `H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns
fslots slots width` with joint pre-adversary honest classical keygen (`permOracleV pinnedOpY`),
**ZERO `balanceKeyOk`**, **ZERO `statementOk`**, **ZERO `hAcc`**, and **ZERO `ChildKnowledgeAfter`
overclaiming**:

## Architecture & Honest Cryptographic Boundary

1. **Section 1 — Multi-Circuit Dominating-Domain Shared-QRO Core & Multi-Arity EP1 / `Aggr2p22`
   FieldBase Engines:**
   - Defines `ThreeCircuitSpongeQuery` (`threeCircuitStepMax`, `threeCircuitChunkMax`,
     `threeCircuitRowMax`), generalizing `TwoCircuitSpongeQuery` cleanly to three distinct STARK
     circuits verified against ONE shared oracle `H`.
   - Instantiates `CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux` at
     `multiArity := true` (ZERO compressed-oracle duplication!) to deliver dominating-domain,
     multi-keygen `BatchStatementHoldsFieldBase` soundness (ZERO `balanceKeyOk`, ZERO `statementOk`)
     for:
     * Full-cap `61.5`-bit EP1 `compact400KBBalanced` (`ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared`),
       `compact400KBFast` (`ep1Fast_fixedKeygenFieldBase_stdQro61_5_shared`), and
       `ultraCompact400KBZk` (`ep1Compact_fixedKeygenFieldBase_stdQro61_5_shared`);
     * Tightened `64.0`-bit EP1 `compact400KBBalanced` (`BatchLogDegLE 23`, ZERO static `hk` via
       `Kmax = 32`, `ep1Balanced_fixedKeygenFieldBase_stdQro64_shared`,
       `ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared`,
       `ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared`, and
       `ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared`), generalizing CertiFRI's
       `stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked` to
       `BatchStatementHoldsFieldBase` over arbitrary dominating multi-circuit domains with honest
       non-vacuous shapes for shipped Option C (`Ep1V6Tiling2SingleShape`), Option B
       (`Ep1V6Tiling2MixedShape`), and multi-chip `OuterLink` (`Ep1V6OuterRecShape`);
     * Tightened `64.0`-bit `Aggr2p22_16ShShape` (`aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared`,
       `multiArity := false`, `BatchLogDegLE 23`, ZERO `balanceKeyOk`/`statementOk`).

2. **Section 2 — Deterministic QROM Semantic Lifts:**
   - **EP1 Outer STARK Lifts (`QromAcceptedEp1OuterBatchShared`):**
     * `outerMirrorLenientHolds_of_qrom_ep1_fieldBase`: lifts an accepted 1-shard EP1 outer batch
       (`OuterLink`) directly to `Refine.Outer.OuterMirrorLenientHolds` (zero external `hMirror`);
     * `outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase` &
       `outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase`: lift an accepted 1-shard
       EP1 outer batch (`OuterTiling2SingleLink` / `OuterTiling2MixedLink` + `fixedActiveOk`)
       constructively to `OuterTiling2NarrowMirrorLenientHolds` (ZERO `MirrorBridge` structure!).
   - **Compiled Aggregator & 19-Shape Root Lifts (`compiledAggrStepWitness_of_qrom_shared_fieldBase`):**
     * Lifts an accepted QROM compiled-aggregator batch (`QromAcceptedBatchShared` +
       `DigestLink` + `CompiledAggrEntrySound`) directly to `CompiledAggrStepWitness` (ZERO
       classical `ByteAns` oracle needed!), and from any explicit witness tree `t` with
       `t.rootStep = w`, `SubtreesAccepted`, `AggrTreeCovered`, and `AllTreeChildrenPinnedAdmissible`
       to full Shape-16 `Catalog` (`QromAggrCatalogConclusion`, including `dynamicLinkDischarges = 0`
       & `ValidElem`), Shape-17 `DynamicLink` (`QromAggrDynamicLinkConclusion`, including
       `EvalSound → R x y` & `PropSound → P x`), and Shape-18 Mode 1/3a `LinkedCheckEnv`
       (`QromAggrLinkedCheckEnvConclusion`, including `ValidLinked`).

3. **Section 3 — Single-Shared-QRO Multi-Arity EP1 Outer STARK + Compiled `IxVM` (2-Circuit) &
   `Frontend → Compiled IxVM + EP1 Outer STARK` (3-Circuit) Headlines:**
   - 2-circuit (`~61.0b` full-cap & `~63.5b` concrete `Ep1V6{Tiling2Single,Tiling2Mixed,OuterRec}Shape + IxVm2p23_4096ShShape`):
     single-run & two-run (zero factor-of-2 loss on `sysV` via `shared_two`!) Compiled `IxVM` in
     `VSet.{u}` composed with EP1 `OuterMirrorLenientHolds` AND constructive bridge-free
     `LeanTiling2V1` Option C (`SingleCircuit`) & Option B (`MixedStrict`).
   - 3-circuit (`Frontend → IxonLite → Compiled IxVM + EP1 Outer STARK`): full-cap `~61.5b`-per-term
     and concrete `~64.0b`-per-term exact 3-term standard-QRO bounds composing
     `FrontendIxVMComposedConclusion hΩ` with EP1 `OuterMirrorLenientHolds` and constructive
     bridge-free `LeanTiling2V1` Option C.

4. **Section 4 — Single-Shared-QRO 2-Key (`kA` Compiled Aggregator + `kV` Compiled `IxVM`) &
   3-Key (`+ Frontend` / `+ EP1 Outer STARK`) `Catalog` / `DynamicLink` / `LinkedCheckEnv`
   Headlines (ZERO `ChildKnowledgeAfter`!):**
   - **Honest QRO Scope Note:** Unlike classical ROM depth-`d` PCD (`CompiledIxVMAggrE2E`), standard
     QRO security here does **NOT** assume quantum rewinding or `ChildKnowledgeAfter` extraction
     for arbitrary-depth hidden subtrees. Every proof whose semantic conclusion is extracted
     (compiled aggregator root `attemptA`, compiled `IxVM` leaf/two-run leaves `attemptB`/`attemptA_V`,
     optional `Frontend` `attemptF`, optional EP1 outer STARK `attemptO`) is explicitly output by
     the quantum adversary and verified against ONE shared standard QRO `H`, while multi-step
     aggregation subtrees remain explicit `AggrTreeWitness` witnesses (`SubtreesAccepted`,
     `AggrTreeCovered`, `AllTreeChildrenPinnedAdmissible`).

   - **Section 4D — Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Outer & Full-Stack
     Standard-QRO Capstones (`_fused_stream_fromExport_perChip`):** lifts the shipped per-chip
     driver pipeline (`buildFromExportPerChip`, `formalKeyOfCertPerChip`,
     `checkCompiledIxVMKeyPinPerChip`, `CertifiedIxVMLinkedBelowStream`) to 2-circuit (`63.5b`
     single-run & two-run `IxVM-C + EP1 Option C`) and 3-circuit full-stack (`64.0b`-per-term
     `IxVM-C + Aggr2p22 + EP1 Option C` across `Catalog`, `DynamicLink`, and `LinkedCheckEnv`),
     under the same explicit-witness standard-QRO boundary (ZERO `ChildKnowledgeAfter`, ZERO
     `MirrorBridge`).

5. **Section 5 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences**
   locking every public theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings;
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds Profile ShardHeader BatchPreamble secondMessage)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.Outer (OuterMirrorLenientHolds outerMirrorLenientHolds_of_source)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness compiledAggrStepWitness_of_eval)
open Refine.EndToEnd.CompiledIxVMAggrE2E (pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges)
open Refine.EndToEnd.CompiledIxVMOuterE2E
  (OuterTiling2NarrowMirrorLenientHolds
   outerTiling2SingleSourceObsHolds_to_narrow_lenient
   outerTiling2MixedSourceObsHolds_to_narrow_lenient)
open Refine.EndToEnd.CompiledIxVMQrom

universe u

/-! ## Section 1: Multi-Circuit Shared-QRO Domains, Combinators & EP1 / `Aggr2p22` FieldBase Engines -/

section SharedDomainsAndCombinators

/-- Joint three-circuit sponge step bound dominating `(B₁, B₂, B₃)`. -/
def threeCircuitStepMax (B₁ B₂ B₃ : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps B₁.toBounds 32)
    (max (pinnedSpongeMaxSteps B₂.toBounds 32) (pinnedSpongeMaxSteps B₃.toBounds 32))

/-- Joint three-circuit sponge chunk bound dominating `((sys₁, B₁), (sys₂, B₂), (sys₃, B₃))`. -/
def threeCircuitChunkMax (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32)
    (max (pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32)
      (pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32))

/-- Joint three-circuit Merkle row-width bound dominating `(sys₁, sys₂, sys₃)`. -/
def threeCircuitRowMax (sys₁ sys₂ sys₃ : System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sys₁ 3 3)
    (max (pinnedSpongeRowMax sys₂ 3 3) (pinnedSpongeRowMax sys₃ 3 3))

/-- Unified finite ideal-sponge + Merkle query domain shared by three distinct pinned STARK
circuits `(sys₁, B₁)`, `(sys₂, B₂)`, and `(sys₃, B₃)`. -/
abbrev ThreeCircuitSpongeQuery (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) : Type :=
  SharedSpongeQuery (threeCircuitStepMax B₁ B₂ B₃)
    (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
    (threeCircuitRowMax sys₁ sys₂ sys₃)

private theorem le_twoCircuitStepMax_1 (B₁ B₂ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ twoCircuitStepMax B₁ B₂ := Nat.le_max_left _ _

private theorem le_twoCircuitStepMax_2 (B₁ B₂ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ twoCircuitStepMax B₁ B₂ := Nat.le_max_right _ _

private theorem le_twoCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤ twoCircuitChunkMax sys₁ B₁ sys₂ B₂ :=
  Nat.le_max_left _ _

private theorem le_twoCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤ twoCircuitChunkMax sys₁ B₁ sys₂ B₂ :=
  Nat.le_max_right _ _

private theorem le_twoCircuitRowMax_1 (sys₁ sys₂ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ twoCircuitRowMax sys₁ sys₂ := Nat.le_max_left _ _

private theorem le_twoCircuitRowMax_2 (sys₁ sys₂ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ twoCircuitRowMax sys₁ sys₂ := Nat.le_max_right _ _

private theorem le_threeCircuitStepMax_1 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ := Nat.le_max_left _ _

private theorem le_threeCircuitStepMax_2 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_threeCircuitStepMax_3 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₃.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

private theorem le_threeCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  Nat.le_max_left _ _

private theorem le_threeCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_threeCircuitChunkMax_3 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

private theorem le_threeCircuitRowMax_1 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ := Nat.le_max_left _ _

private theorem le_threeCircuitRowMax_2 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_threeCircuitRowMax_3 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₃ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

private theorem measProb_congr_pred_outer {S : Type*} [Fintype S]
    {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    {ψ₁ ψ₂ : QState S} (hPQ : ∀ s, P s ↔ Q s) (hψ : ψ₁ = ψ₂) :
    measProb P ψ₁ = measProb Q ψ₂ := by
  subst hψ
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · simp [proj, hP, (hPQ s).mp hP]
  · simp [proj, hP, mt (hPQ s).mpr hP]

private theorem avg_measProb_le_add_outer {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q R : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)] [∀ H, DecidablePred (R H)]
    {ψ : (X → Y) → QState S}
    (hPQR : ∀ H a, P H a → Q H a ∨ R H a) {b1 b2 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) ≤ b2) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 := by
  have hsum : ∑ H, measProb (P H) (ψ H) ≤
      ∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun H _ => measProb_le_add_of_imp (hPQR H) (ψ H)
  calc (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H)
      ≤ (1 / (Fintype.card (X → Y) : ℝ)) *
          (∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) +
          (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) := by ring
    _ ≤ b1 + b2 := add_le_add hb1 hb2

private theorem avg_measProb_le_add3_outer {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q₁ Q₂ Q₃ : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q₁ H)]
    [∀ H, DecidablePred (Q₂ H)] [∀ H, DecidablePred (Q₃ H)]
    {ψ : (X → Y) → QState S}
    (hImp : ∀ H a, P H a → Q₁ H a ∨ Q₂ H a ∨ Q₃ H a) {b1 b2 b3 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₁ H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₂ H) (ψ H) ≤ b2)
    (hb3 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₃ H) (ψ H) ≤ b3) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 + b3 := by
  classical
  have h23 :
      (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (fun a => Q₂ H a ∨ Q₃ H a) (ψ H) ≤
        b2 + b3 :=
    avg_measProb_le_add_outer (fun _ _ h => h) hb2 hb3
  have h123 := avg_measProb_le_add_outer hImp hb1 h23
  linarith

private theorem qrom61_two_term_le_max_outer {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
      (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 61) ^ 2) := by
  have hm_a : a ≤ max a b := le_max_left a b
  have hm_b : b ≤ max a b := le_max_right a b
  have ha2 : a ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith) hm_a
  have hb2 : b ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith) hm_b
  have hstep :
      (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha2 (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb2 (by positivity)) (by norm_num))
  refine hstep.trans_eq ?_
  ring

private theorem qrom63_5_two_term_le_max_outer {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
      (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 127) := by
  have hm_a : a ≤ max a b := le_max_left a b
  have hm_b : b ≤ max a b := le_max_right a b
  have ha2 : (a / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith) (div_le_div_of_nonneg_right hm_a (by positivity))
  have hb2 : (b / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith) (div_le_div_of_nonneg_right hm_b (by positivity))
  have hstep :
      (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) +
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb2 (by norm_num))
  refine hstep.trans_eq ?_
  ring

private noncomputable def singleKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedMats starkModel sys T))

private theorem queryBound_singleKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (singleKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T).QueryBound (fixedRootQueries starkModel sys T) :=
  queryBound_compileComp _ _ (queryBound_merkleRootComp spongeIface _)

private theorem run_singleKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (singleKeygenComp stepMax chunkMax rowMax sys T).run H =
      sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
  dsimp only [singleKeygenComp, sharedFixedRootH]
  rw [run_compileComp_eq _ _ H, run_merkleRootComp_eq,
    ← root_inputHasher_fixedMatsF s₀ starkModel sys T (sharedSpongeOracle stepMax chunkMax rowMax H)]

private noncomputable def twoKeygenComp {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (B₁ B₂ : BatchBounds) :
    OracleComp (fun _ : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (singleKeygenComp (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
    (twoCircuitRowMax sys₁ sys₂) sys₁ T₁).bind fun d₁ =>
    (singleKeygenComp (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
      (twoCircuitRowMax sys₁ sys₂) sys₂ T₂).bind fun d₂ =>
      .pure (d₁, d₂)

private theorem queryBound_twoKeygenComp_1 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (twoKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
      (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂) :=
  ((queryBound_singleKeygenComp _ _ _ sys₁ T₁).bind fun _ =>
    (queryBound_singleKeygenComp _ _ _ sys₂ T₂).bind fun _ =>
      queryBound_pure _ 0).mono (by omega)

private theorem queryBound_twoKeygenComp_2 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (twoKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₁ T₁) :=
  (queryBound_twoKeygenComp_1 sys₁ sys₂ T₁ T₂ B₁ B₂).mono (by omega)

private theorem run_twoKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ : System Goldilocks Digest)
    (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds)
    (H : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) :
    (twoKeygenComp sys₁ sys₂ T₁ T₂ B₁ B₂).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (twoCircuitStepMax B₁ B₂)
        (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H,
       sharedFixedRootH s₀ sys₂ T₂ (twoCircuitStepMax B₁ B₂)
        (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H) := by
  simp [twoKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_singleKeygenComp s₀]

private noncomputable def threeKeygenComp {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds) :
    OracleComp (fun _ : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  let s := threeCircuitStepMax B₁ B₂ B₃
  let c := threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃
  let r := threeCircuitRowMax sys₁ sys₂ sys₃
  (singleKeygenComp s c r sys₁ T₁).bind fun d₁ =>
    (singleKeygenComp s c r sys₂ T₂).bind fun d₂ =>
      (singleKeygenComp s c r sys₃ T₃).bind fun d₃ =>
        .pure (d₁, d₂, d₃)

private theorem queryBound_threeKeygenComp_1 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
      (fixedRootQueries starkModel sys₁ T₁ +
        (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃)) :=
  ((queryBound_singleKeygenComp _ _ _ sys₁ T₁).bind fun _ =>
    (queryBound_singleKeygenComp _ _ _ sys₂ T₂).bind fun _ =>
      (queryBound_singleKeygenComp _ _ _ sys₃ T₃).bind fun _ =>
        queryBound_pure _ 0).mono (by omega)

private theorem queryBound_threeKeygenComp_2 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_threeKeygenComp_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

private theorem queryBound_threeKeygenComp_3 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
      (fixedRootQueries starkModel sys₃ T₃ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂)) :=
  (queryBound_threeKeygenComp_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

private theorem run_threeKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds)
    (H : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ → PinnedSpongeAns fslots slots width) :
    (threeKeygenComp sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (threeCircuitStepMax B₁ B₂ B₃)
        (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₂ T₂ (threeCircuitStepMax B₁ B₂ B₃)
        (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₃ T₃ (threeCircuitStepMax B₁ B₂ B₃)
        (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H) := by
  simp [threeKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_singleKeygenComp s₀]

private theorem two_circuit_combine_outer
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys₁ sys₂ : System Goldilocks Digest)
    (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad P₁ P₂ : (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (P₁ H)] [∀ H, DecidablePred (P₂ H)]
    {b₁ b₂ : ℝ}
    (hBound₁ : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₁ H)
        (runWithOracle H (advU ((twoKeygenComp sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((twoKeygenComp sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hImp : ∀ H a, PBad H a → P₁ H a ∨ P₂ H a) :
    let stepMax := twoCircuitStepMax B₁ B₂
    let chunkMax := twoCircuitChunkMax sys₁ B₁ sys₂ B₂
    let rowMax := twoCircuitRowMax sys₁ sys₂
    (1 / (Fintype.card
        (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ b₁ + b₂ := by
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H (advU ((twoKeygenComp sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_outer (fun _ => Iff.rfl) (by rw [run_twoKeygenComp s₀])
  rw [hSumEq]
  exact avg_measProb_le_add_outer hImp hBound₁ hBound₂

private theorem three_circuit_combine_outer
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds)
    {advU : Digest × Digest × Digest → ℕ →
      QState (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad P₁ P₂ P₃ : (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
      PinnedSpongeAns fslots slots width) →
      ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (P₁ H)]
    [∀ H, DecidablePred (P₂ H)] [∀ H, DecidablePred (P₃ H)]
    {b₁ b₂ b₃ : ℝ}
    (hBound₁ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₁ H)
        (runWithOracle H (advU ((threeKeygenComp sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((threeKeygenComp sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBound₃ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₃ H)
        (runWithOracle H (advU ((threeKeygenComp sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₃)
    (hImp : ∀ H a, PBad H a → P₁ H a ∨ P₂ H a ∨ P₃ H a) :
    let stepMax := threeCircuitStepMax B₁ B₂ B₃
    let chunkMax := threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃
    let rowMax := threeCircuitRowMax sys₁ sys₂ sys₃
    (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ → PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ b₁ + b₂ + b₃ := by
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H (advU ((threeKeygenComp sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_outer (fun _ => Iff.rfl) (by rw [run_threeKeygenComp s₀])
  rw [hSumEq]
  exact avg_measProb_le_add3_outer hImp hBound₁ hBound₂ hBound₃

end SharedDomainsAndCombinators

/-! ### Section 1B: Multi-Arity EP1 & `Aggr2p22` Dominating-Domain FieldBase QRO Engines -/

section Ep1AndAggrQromEngines

private theorem stdQro61_5_ep1_fixedKeygenFieldBase_dom_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (θ : ℝ) (L : ℕ)
    (hcap : 0 < sys.fri.maxLogArity)
    (hlb : sys.fri.logBlowup = 4)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 L B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ 4 < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ 4) / (θ ^ 2 - (1 / 2 : ℝ) ^ 4) < (L : ℝ) + 1)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots)
    (hstep : ∀ d : Digest,
      PinPcsStep (pinPcs (fslots := fslots) (slots := slots) (width := width)
        true starkModel (sys.withFixedCommit d) θ) ((3 / 4 : ℝ) / 2 ^ 128))
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Cryptix.CertiFRI.Stark.Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs true starkModel (sys.withFixedCommit d) θ
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    s₀ sys T θ B true hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj (fun _ => hcap)
    (sdoomedPinnedFam starkModel sys θ B.toBounds _ Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys θ B.toBounds _ Pd)
    (fun d => batchVariant (sys.withFixedCommit d) B.toBounds _)
    Pd (fun _ _ _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => True)
    (fun d a _ _ hpre => batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
      (sys := sys.withFixedCommit d)
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
      (Fp3Model.natCast_inj_le hNp) hpre)
    (fun d γ i proof hi => batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
      (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
    (Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hθ0 hθ1 (by rw [hlb]; exact hgap) (by positivity)
    (fun d msgs chals hlen hd m_msg =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := L) (by positivity) hθ0 hθ1
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < θ ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hlb]; exact hgap)
        (show (θ - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) < (L : ℝ) + 1 by
          change (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (L : ℝ) + 1
          rw [hlb]; exact hL)
        hfslots (hstep d) hlen m_msg hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds L hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have hEqProb :
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
            True ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_outer (fun a => by simp) rfl
  rw [hEqProb]
  have hQ' : ((Q + NT_aux) + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + Nv + 2 * NT = Q + Nv + 2 * NT + NT_aux := by omega
    rw [this]; exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + Nv + NT + (NT + NT_aux) = (Q + NT_aux) + Nv + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  calc 32 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + (Nv : ℝ) + 2 * (NT : ℝ)) ^ 2) / (2 : ℝ) ^ 123) :=
        harith
    _ = (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by push_cast; ring

section Ep1FullCapShared

variable
  {fslots slots width stepMax chunkMax rowMax : ℕ}
  {D_out W_aux : Type} [Fintype W_aux]
  (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
  (hadm : sys.admissible = true)
  (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
  (hT : fixedTraceOk sys T = true)
  (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
  (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
  (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
  (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
    PinnedSpongeAns fslots slots width) D_out)
  (d0 : D_out) (projD : D_out → Digest)
  (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
  (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
    projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
  (hfslots : 32 ≤ fslots) (hwidth : 32 ≤ width)
  {advU : D_out → ℕ →
    QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux)) →
    QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
  (hAdvU : ∀ dout k, IsUnitary (advU dout k))
  {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
    (PinnedSpongeAns fslots slots width × W_aux))}
  (hψ0 : IsUnitState ψ0)
  {Q Nv : ℕ}
  (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
  (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
  (attempt : D_out →
    SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
    PAttemptPruned Goldilocks GoldilocksExt3 Digest)
  [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
    DecidablePred (fun a =>
      let dout := keygenComp.run H
      let d := projD dout
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)]

include hadm hmainOk hT hstepMax hchunkMax hrowMax d0 hNT_all hkg_proj hfslots hwidth
  hAdvU hψ0 hQ hNv

/-- **Full-cap `61.5`-bit dominating-domain multi-keygen standard-QRO soundness for EP1
`compact400KBBalanced` (`multiArity = true`)** yielding `BatchStatementHoldsFieldBase` with
**ZERO `balanceKeyOk`**, **ZERO `statementOk`**, and **ZERO `BatchLogDegLE`**. -/
theorem ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hslots : 59 ≤ slots) :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQro61_5_ep1_fixedKeygenFieldBase_dom_core s₀ sys T B (77 / 256) 8 hcap hlb
    hadm hpinOk hmainOk hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots
    (fun d => pinPcsStep_multi (sys := sys.withFixedCommit d) hcap (by positivity) hfslots
      (by
        show (sys.withFixedCommit d).fri.numQueries + 1 ≤ slots
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact hslots)
      hwidth
      (by
        show (sys.withFixedCommit d).fri.commitPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact Nat.zero_le _)
      (by
        show (sys.withFixedCommit d).fri.queryPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        dsimp only [FriParams.compact400KBBalanced]
        omega)
      (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced (sys.withFixedCommit d) hfri hcap v hs))
    hAdvU hψ0 hQ hNv attempt

/-- **Full-cap `61.5`-bit dominating-domain multi-keygen standard-QRO soundness for EP1
`compact400KBFast` (`multiArity = true`)** yielding `BatchStatementHoldsFieldBase` with
**ZERO `balanceKeyOk`**, **ZERO `statementOk`**, and **ZERO `BatchLogDegLE`**. -/
theorem ep1Fast_fixedKeygenFieldBase_stdQro61_5_shared
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
    (hslots : 63 ≤ slots) :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQro61_5_ep1_fixedKeygenFieldBase_dom_core s₀ sys T B (79 / 256) 7 hcap hlb
    hadm hpinOk hmainOk hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots
    (fun d => pinPcsStep_multi (sys := sys.withFixedCommit d) hcap (by positivity) hfslots
      (by
        show (sys.withFixedCommit d).fri.numQueries + 1 ≤ slots
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact hslots)
      hwidth
      (by
        show (sys.withFixedCommit d).fri.commitPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact Nat.zero_le _)
      (by
        show (sys.withFixedCommit d).fri.queryPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        dsimp only [FriParams.compact400KBFast]
        omega)
      (fun v hs => rbrSound_pcsTensorPMulti_compact400KBFast (sys.withFixedCommit d) hfri hcap v hs))
    hAdvU hψ0 hQ hNv attempt

/-- **Full-cap `61.5`-bit dominating-domain multi-keygen standard-QRO soundness for EP1
`ultraCompact400KBZk` (`multiArity = true`, ordinary non-hiding shape)** yielding
`BatchStatementHoldsFieldBase` with **ZERO `balanceKeyOk`**, **ZERO `statementOk`**, and
**ZERO `BatchLogDegLE`**. -/
theorem ep1Compact_fixedKeygenFieldBase_stdQro61_5_shared
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hslots : 56 ≤ slots) :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQro61_5_ep1_fixedKeygenFieldBase_dom_core s₀ sys T B (37 / 128) 10 hcap hlb
    hadm hpinOk hmainOk hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots
    (fun d => pinPcsStep_multi (sys := sys.withFixedCommit d) hcap (by positivity) hfslots
      (by
        show (sys.withFixedCommit d).fri.numQueries + 1 ≤ slots
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact hslots)
      hwidth
      (by
        show (sys.withFixedCommit d).fri.commitPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        exact Nat.zero_le _)
      (by
        show (sys.withFixedCommit d).fri.queryPowBits ≤ width
        rw [show (sys.withFixedCommit d).fri = sys.fri from rfl, hfri]
        dsimp only [FriParams.ultraCompact400KBZk]
        omega)
      (fun v hs => rbrSound_pcsTensorPMulti_ultraCompact400KBZk (sys.withFixedCommit d) hfri hcap v hs))
    hAdvU hψ0 hQ hNv attempt

end Ep1FullCapShared

/-- **Tightened `64.0`-bit dominating-domain multi-keygen standard-QRO soundness for EP1
`compact400KBBalanced` (`multiArity = true`, `BatchLogDegLE 23`, ZERO static `hk` via `Kmax = 32`)**
yielding `BatchStatementHoldsFieldBase` with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**.
Generalizes CertiFRI's `stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked`
to `BatchStatementHoldsFieldBase` and arbitrary multi-circuit dominating domains. -/
theorem ep1Balanced_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B < Goldilocks.order)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hmainW := Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound hmainOk
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hN : BoundsLE sys B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) :=
    ⟨by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL13 : ((289 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((289 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (13 : ℕ) + 1 := by
    rw [hlb]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    s₀ sys T (289 / 1024) B true hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj (fun _ => hcap)
    (sdoomedPinnedFamMultiH sys 23 32 (289 / 1024) B.toBounds
      (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamMultiH sys 23 32 (289 / 1024) B.toBounds
      (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds
      (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) 23)
    (fun d => pinPcsMultiH (sys.withFixedCommit d) (23 + sys.fri.logBlowup) 32 (289 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 (sys.withFixedCommit d)
      B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) 23 (289 / 1024) hpreH msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsMultiH (sys.withFixedCommit d) (23 + sys.fri.logBlowup) 32 (289 / 1024))
        (L := 13) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (289 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hlb]; norm_num) hL13 hfslots
        (by
          show PinPcsStep
            (pinPcsMultiH (sys.withFixedCommit d) (23 + sys.fri.logBlowup) 32 (289 / 1024)) _
          rw [hlb]
          exact pinPcsStep_multiH_ep1Balanced_289_133_k (sys.withFixedCommit d) hfri (by decide)
            hfslots hslots hwidth)
        hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 13 hC hZ hβ hγ
          (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have hQ' : (Q + NT_aux) + Nv + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + Nv + NT + (NT + NT_aux) = (Q + NT_aux) + Nv + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast
  ring

/-- Honest non-vacuous Endpoint 1 shape ceiling for shipped Option C (`OuterTiling2SingleLink`,
horizontally packed `SingleCircuit.pack` of `StarkShrinkNarrow.{recursionProgram,compressWrapProgram}`
and `FixedHopKey.program`, `1` circuit, `maxPreDeg = 23`, `maxWidth ≤ 2 ^ 20`, `maxC ≤ 2 ^ 24`,
full-cap `sys.maxLogDegree = 28` compatible `maxZ`/`maxCoset`, `FriParams.compact400KBBalanced`).
All five `133`-bit numeric ceilings clear `2 ^ 56` (`v6_133_nat_bound_of_le_pow56`). -/
abbrev Ep1V6Tiling2SingleShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  Ep1V6ShapeBounds sys B 23 1 (2 ^ 20) (2 ^ 24) (2 ^ 48) (2 ^ 40) (2 ^ 40) (2 ^ 44) (2 ^ 10)

/-- Honest non-vacuous Endpoint 1 shape ceiling for shipped Option B (`OuterTiling2MixedLink`,
multi-circuit `MixedCompact` tiling of `StarkShrinkNarrow` up to `4096` circuits, `maxPreDeg = 23`,
`maxWidth ≤ 2 ^ 20`, `maxC ≤ 2 ^ 24`, full-cap `sys.maxLogDegree = 28` compatible `maxZ`/`maxCoset`,
`FriParams.compact400KBBalanced`). All five `133`-bit numeric ceilings clear `2 ^ 56`. -/
abbrev Ep1V6Tiling2MixedShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  Ep1V6ShapeBounds sys B 23 (2 ^ 12) (2 ^ 20) (2 ^ 24) (2 ^ 48) (2 ^ 48) (2 ^ 40) (2 ^ 44) (2 ^ 10)

/-- Honest non-vacuous Endpoint 1 shape ceiling for shipped multi-chip `OuterLink`
(`MultiStark.recursionProgram`, up to `128` circuits — comfortably above the ~53 shipped chips —
`maxPreDeg = 23`, `maxWidth ≤ 2 ^ 16`, `maxC ≤ 2 ^ 20`, full-cap `sys.maxLogDegree = 28` compatible
`maxZ`/`maxCoset`, `FriParams.compact400KBBalanced`). All five `133`-bit numeric ceilings clear `2 ^ 56`. -/
abbrev Ep1V6OuterRecShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  Ep1V6ShapeBounds sys B 23 128 (2 ^ 16) (2 ^ 20) (2 ^ 48) (2 ^ 44) (2 ^ 40) (2 ^ 44) (2 ^ 10)

/-- Pure-kernel discharge for shipped Option C `Ep1V6Tiling2SingleShape` (8-ary
`compact400KBBalanced`, full-cap `sys.maxLogDegree = 28` compatible). -/
theorem ep1Tiling2Single_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Ep1V6Tiling2SingleShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ep1_v6_hypotheses_of_ceilings h
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for shipped Option B `Ep1V6Tiling2MixedShape` (8-ary
`compact400KBBalanced`, full-cap `sys.maxLogDegree = 28` compatible). -/
theorem ep1Tiling2Mixed_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Ep1V6Tiling2MixedShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ep1_v6_hypotheses_of_ceilings h
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for shipped multi-chip `Ep1V6OuterRecShape` (8-ary
`compact400KBBalanced`, full-cap `sys.maxLogDegree = 28` compatible). -/
theorem ep1OuterRec_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Ep1V6OuterRecShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ep1_v6_hypotheses_of_ceilings h
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- **Tightened `64.0`-bit dominating-domain multi-keygen standard-QRO soundness for shipped Option C
`Ep1V6Tiling2SingleShape`** yielding `BatchStatementHoldsFieldBase` with **ZERO `balanceKeyOk`**
and **ZERO `statementOk`**. -/
theorem ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : Ep1V6Tiling2SingleShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1Tiling2Single_hypotheses hshape
  exact ep1Balanced_fixedKeygenFieldBase_stdQro64_shared s₀ sys T B hshape.hfri hshape.hadm
    hshape.hmainOk hT hpreH hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Tightened `64.0`-bit dominating-domain multi-keygen standard-QRO soundness for shipped Option B
`Ep1V6Tiling2MixedShape`** yielding `BatchStatementHoldsFieldBase` with **ZERO `balanceKeyOk`**
and **ZERO `statementOk`**. -/
theorem ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : Ep1V6Tiling2MixedShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1Tiling2Mixed_hypotheses hshape
  exact ep1Balanced_fixedKeygenFieldBase_stdQro64_shared s₀ sys T B hshape.hfri hshape.hadm
    hshape.hmainOk hT hpreH hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Tightened `64.0`-bit dominating-domain multi-keygen standard-QRO soundness for shipped
multi-chip `Ep1V6OuterRecShape`** yielding `BatchStatementHoldsFieldBase` with
**ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : Ep1V6OuterRecShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1OuterRec_hypotheses hshape
  exact ep1Balanced_fixedKeygenFieldBase_stdQro64_shared s₀ sys T B hshape.hfri hshape.hadm
    hshape.hmainOk hT hpreH hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Tightened `64.0`-bit dominating-domain multi-keygen standard-QRO soundness for
`Ix.Cert.Security.Aggr2p22_16ShShape`** (`multiArity = false`, `BatchLogDegLE 23`, 60 circuits,
16 shards) yielding `BatchStatementHoldsFieldBase` with **ZERO `balanceKeyOk`** and
**ZERO `statementOk`**. -/
theorem aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : Aggr2p22_16ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_hypotheses hshape
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hshape.hadm
  have hmainW := Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound hshape.hmainOk
  have hbl := hshape.hlogBlowup
  have hN : BoundsLE sys B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) :=
    ⟨by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    s₀ sys T (553 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamH sys (553 / 1024) B.toBounds
      (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds
      (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) 23)
    (fun d => pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH (sys.withFixedCommit d)
      B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) (553 / 1024) hbl hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hshape.hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hshape.hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hshape.hnumQueries hshape.hqueryPow
          hfslots hslots hwidth hcommit hquery) hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have hQ' : (Q + NT_aux) + Nv + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + Nv + NT + (NT + NT_aux) = (Q + NT_aux) + Nv + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast
  ring

end Ep1AndAggrQromEngines

/-! ## Section 2: Deterministic QROM Semantic Lifts (EP1 Outer Mirror, `LeanTiling2V1`, & Compiled Aggregator) -/

section DeterministicQromLifts

/-- Shared-QRO acceptance predicate for a 1-shard multi-arity EP1 outer STARK batch over
`SharedSpongeQuery stepMax chunkMax rowMax`: combines CertiFRI's multi-arity ideal-sponge + Merkle
pinned batch verifier (`multiArity = true`), `BatchCoveredPinned`, and the 1-shard no-messages shape
(`headers.size = 1`, `messages = #[]`). -/
def QromAcceptedEp1OuterBatchShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
    (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
  BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
  pa.batch.preamble.headers.size = 1 ∧
  pa.batch.preamble.messages = #[]

private theorem ep1OuterFacts_of_qrom_shared_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hfixed : sys.FixedOk)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hQacc : QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sys B H d pa)
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    ∃ hdr : ShardHeader Goldilocks Digest,
      pa.batch.preamble.headers = #[hdr] ∧
      pa.batch.preamble.messages = #[] ∧
      hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pa.batch.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pa.batch.preamble,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        B pa.batch.preamble := by
  obtain ⟨hacc, hcov, hsz, hmsgs⟩ := hQacc
  have hpreEq : ∃ hdr : ShardHeader Goldilocks Digest, pa.batch.preamble.headers = #[hdr] := by
    rcases hhdrs : pa.batch.preamble.headers with ⟨l⟩
    rw [hhdrs] at hsz
    cases l with
    | nil => simp at hsz
    | cons hdr tl =>
      cases tl with
      | nil => exact ⟨hdr, rfl⟩
      | cons _ _ => simp at hsz
  obtain ⟨hdr, hhdrEq⟩ := hpreEq
  have hpreOk : PreOk (sys.withFixedCommit d) B.toBounds pa.batch.preamble :=
    preOk_of_accepts hacc hcov
  have hhdrOk := hpreOk.header hdr (by rw [hhdrEq]; simp)
  have hact : hdr.active.size = sys.circuits.size := hhdrOk.active
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdrMem, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdrMem q.2.2 hm
  have hdeg : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree := by
    intro q hq
    obtain ⟨hhdrMem, _⟩ := header_mem_of_mem_shardPairs hq
    have hqHdr : q.2.1 = hdr := by
      rw [hhdrEq] at hhdrMem
      simpa using hhdrMem
    rw [hqHdr]
    exact hhdrOk.logDegree_le _
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sys.withFixedCommit d) hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo
  exact ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩

/-- **Deterministic EP1 Outer QROM → `OuterMirrorLenientHolds` Lift:**
lifts any shared-QRO accepted 1-shard EP1 outer batch satisfying `BatchStatementHoldsFieldBase`
through `OuterLink` and `retainedOkB retainedNamesRec` directly into
`Refine.Outer.OuterMirrorLenientHolds` (ZERO external `hMirror`). -/
theorem outerMirrorLenientHolds_of_qrom_ep1_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hretO : retainedOkB retainedNamesRec LO.cert = true)
    (hfixedO : sysO.FixedOk)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {s₀ d : Digest} {BO : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H d pa)
    (hFB : BatchStatementHoldsFieldBase starkModel sysO TO BO pa.batch.preamble) :
    OuterMirrorLenientHolds pa.batch.preamble := by
  obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩ :=
    ep1OuterFacts_of_qrom_shared_fieldBase hfixedO hplainCO hTO hQacc hFB
  have hSrc : OuterSourceHolds LO pa.batch.preamble := by
    intro a b hclaims
    rw [← claimFpOf_digestPair] at hclaims
    obtain ⟨value, heap, calls, hobs, hrom, hbound, -⟩ :=
      outerConsumerOf_fieldPlainBase_claimed LO hFPB hhdrEq hmsgs hact hheights hdeg hclaims _
        (circuitSoundClaimedOf_true recursionSource recursionEntry (tupleArgs (widths := [8, 8])))
    rw [tupleArgs_digestPair] at hobs
    exact ⟨value, heap, calls, hobs, hrom, hbound⟩
  exact outerMirrorLenientHolds_of_source hretO hSrc

/-- **Constructive, Bridge-Free EP1 Outer QROM → `LeanTiling2V1` Option C (`SingleCircuit`,
UNGUARDED) `OuterTiling2NarrowMirrorLenientHolds` Lift:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! -/
theorem outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfixedO : sysO.FixedOk)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {s₀ d : Digest} {BO : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H d pa)
    (hFB : BatchStatementHoldsFieldBase starkModel sysO TO BO pa.batch.preamble) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pa.batch.preamble := by
  obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩ :=
    ep1OuterFacts_of_qrom_shared_fieldBase hfixedO hplainCO hTO hQacc hFB
  have hObs : OuterTiling2SingleSourceObsHolds LO pa.batch.preamble := by
    intro R hclaims
    obtain ⟨w, t, hW, hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW
    exact outerTiling2Single_obsFn_of_tables LO R hhdrEq hmsgs hact hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO
    hretO hObs

/-- **Constructive, Bridge-Free EP1 Outer QROM → `LeanTiling2V1` Option B (`MixedCompact`, strict
`Admissible.fixedActiveOk`) `OuterTiling2NarrowMirrorLenientHolds` Lift:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! -/
theorem outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfixedO : sysO.FixedOk)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {s₀ d : Digest} {BO : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H d pa)
    (hfixedAct : Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO pa.batch.preamble = true)
    (hFB : BatchStatementHoldsFieldBase starkModel sysO TO BO pa.batch.preamble) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pa.batch.preamble := by
  obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩ :=
    ep1OuterFacts_of_qrom_shared_fieldBase hfixedO hplainCO hTO hQacc hFB
  have hObs : OuterTiling2MixedSourceObsHolds LO pa.batch.preamble := by
    intro R hclaims
    obtain ⟨w, t, hW, hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW
    exact outerTiling2Mixed_obsFn_of_tables LO R hhdrEq hmsgs hact hfixedAct hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO
    hretO hObs

/-- **Deterministic QROM Compiled-Aggregator Step Lift:**
lifts any shared-QRO accepted compiled-aggregator batch (`QromAcceptedBatchShared` +
`BatchStatementHoldsFieldBase`) through `DigestLink` and `CompiledAggrEntrySound` directly into
`∃ w, CompiledAggrStepWitness sourceA entryA a b w` — ZERO classical `ByteAns` oracle needed! -/
theorem compiledAggrStepWitness_of_qrom_shared_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {sourceA : Generic.Source Fp} {entryA : String}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hfixedA : sysA.FixedOk)
    (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
    (hTA : fixedTraceOk sysA TA = true)
    {s₀ d : Digest} {BA : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H d pa)
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sysA
      pa.batch.preamble + 1 < 2 ^ 63)
    {a b : Digest8}
    (hcl : batchClaimsFp pa.batch.preamble = [claimFpOf idxA (tupleWords (digestPair a b))])
    (hFB : BatchStatementHoldsFieldBase starkModel sysA TA BA pa.batch.preamble) :
    ∃ w : AggregatePure.AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w := by
  obtain ⟨hacc, _, hmsg, hrowsCap⟩ := hQacc
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sysA.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sysA.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdr, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdr q.2.2 hm
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sysA.withFixedCommit d) hfixedA
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysA TA Goldilocks.toZMod
      BA pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainCA hTA hheights htwo
  obtain ⟨rom, table, valid, _, size, checked⟩ := memoFacts_of_fieldPlainBase linkA
    hFPB hmsg (Pinned.batchRowsOk_of_withCap hrowsCap) hheights htwo hlk hcl
  have decoded := linkA.decoded
  rw [unitA] at decoded
  obtain ⟨_, heap, _, obs, rep, _⟩ :=
    linkA.cert.prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed
      linkA.cert.compiled linkA.cert.depthCertified linkA.cert.bitsLe24 linkA.cert.plan
      linkA.cert.wellFormedActivation (List.mem_singleton.mpr rfl) valid
      (linkA.signed (digestPair a b)) (linkA.rooted (digestPair a b))
      (linkA.outside (digestPair a b)) size checked (linkA.arguments (digestPair a b)) decoded
  cases rep with
  | tuple items =>
    cases items
    have ev : EvalFn sourceA.world entryA
        [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] (.tuple []) heap :=
      (tupleArgs_digestPair a b) ▸ obs.erase
    exact compiledAggrStepWitness_of_eval hEntryA ev

/-- **QROM Shape-16 `Catalog` (`.ixc`) Aggregator Root Conclusion (`QromAggrCatalogConclusion`):**
bundles the unconditionally QROM-extracted `CompiledAggrStepWitness` on `(a, b)` together with full
Shape-16 `Catalog` derivation soundness (`PinnedAcceptedAggrTree`, `AggrDerivation19`,
`AggrNodeHolds`, `dynamicLinkDischarges = 0`, and `∀ bM S Ax, members (bM, S, Ax) → ∀ x, S x →
ValidElem bM Ax x`) for any explicit witness tree `t` rooted at `w` (`t.rootStep = w`,
`SubtreesAccepted`, `AggrTreeCovered`, `AllTreeChildrenPinnedAdmissible`) — ZERO
`ChildKnowledgeAfter` overclaiming! -/
def QromAggrCatalogConclusion
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (sourceA : Generic.Source Fp) (entryA : String) (a b : Digest8) : Prop :=
  ∃ w : AggregatePure.AggrStepWitness,
    CompiledAggrStepWitness sourceA entryA a b w ∧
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
      _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      ∀ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop),
        ctx.stmtOfDigest (digest32OfDigest8 b) = .catalogStmt members →
        (∀ tPin : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members),
          tPin.dynamicLinkDischarges = 0) ∧
        (∀ bM S Ax, members (bM, S, Ax) → ∀ x, S x → ValidElem bM Ax x)

/-- **QROM Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) Aggregator Root
Conclusion (`QromAggrDynamicLinkConclusion`):**
bundles the unconditionally QROM-extracted `CompiledAggrStepWitness` on `(a, b)` together with full
Shape-17 `DynamicLink` reification for any explicit witness tree `t` rooted at `w` — ZERO
`ChildKnowledgeAfter` overclaiming! -/
def QromAggrDynamicLinkConclusion
    (accepts : Ix.DynamicLink.TraceRelation)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (sourceA : Generic.Source Fp) (entryA : String) (a b : Digest8) : Prop :=
  ∃ w : AggregatePure.AggrStepWitness,
    CompiledAggrStepWitness sourceA entryA a b w ∧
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
      _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      ∀ (s : Ix.DynamicLink.DynamicLinkStatement),
        ctx.stmtOfDigest (digest32OfDigest8 b) = .dynamicLinkStmt s →
        sem.DynamicLinkValid s ∧
        (∀ (α β : Type) (encode : α → β → Array UInt64) (R : α → β → Prop) (x : α) (y : β),
          encode x y = s.expectedMultiStarkClaim →
          Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R →
          R x y) ∧
        (∀ (α : Type) (encode : α → Array UInt64) (P : α → Prop) (x : α),
          encode x = s.expectedMultiStarkClaim →
          Ix.DynamicLink.PropSound accepts s.circuit.vkDigest s.circuit.entryIdx encode P →
          P x)

/-- **QROM Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` Aggregator Root Conclusion
(`QromAggrLinkedCheckEnvConclusion`):**
bundles the unconditionally QROM-extracted `CompiledAggrStepWitness` on `(a, b)` together with full
Shape-18 Linked `CheckEnv` soundness (`∀ x, S x → ValidLinked bL Ax Linked x`) for any explicit
witness tree `t` rooted at `w` — ZERO `ChildKnowledgeAfter` overclaiming! -/
def QromAggrLinkedCheckEnvConclusion
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (sourceA : Generic.Source Fp) (entryA : String) (a b : Digest8) : Prop :=
  ∃ w : AggregatePure.AggrStepWitness,
    CompiledAggrStepWitness sourceA entryA a b w ∧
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
      _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
      ∀ (bL : _root_.Address) (S Ax : _root_.Address → Prop)
        (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop),
        ctx.stmtOfDigest (digest32OfDigest8 b) =
          .checkEnv (.linked bL) S (fun _ => False) Ax (fun _ => False) Linked →
        ∀ x, S x → ValidLinked bL Ax Linked x

/-- Deterministic lift from `CompiledAggrStepWitness` to Shape-16 `QromAggrCatalogConclusion`. -/
theorem qromAggrCatalogConclusion_of_stepWitness
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x)
    {sourceA : Generic.Source Fp} {entryA : String} {a b : Digest8}
    {w : AggregatePure.AggrStepWitness}
    (hw : CompiledAggrStepWitness sourceA entryA a b w) :
    QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA a b := by
  refine ⟨w, hw, fun ctx t hrootEq hsub hcov hadm => ?_⟩
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  obtain ⟨hRootAcc, hPin, hDer, hHolds⟩ :=
    AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm
  refine ⟨hRootAcc, hPin, hDer, hHolds, fun members hEq => ?_⟩
  rw [hEq] at hDer
  exact ⟨fun tPin => pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges tPin,
    _root_.Aggr.aggrDerivation19_catalog_sound hWf hStep hDer⟩

/-- Deterministic lift from `CompiledAggrStepWitness` to Shape-17
`QromAggrDynamicLinkConclusion`. -/
theorem qromAggrDynamicLinkConclusion_of_stepWitness
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {sourceA : Generic.Source Fp} {entryA : String} {a b : Digest8}
    {w : AggregatePure.AggrStepWitness}
    (hw : CompiledAggrStepWitness sourceA entryA a b w) :
    QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA a b := by
  refine ⟨w, hw, fun ctx t hrootEq hsub hcov hadm => ?_⟩
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  obtain ⟨hRootAcc, hPin, hDer, hHolds⟩ :=
    AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm
  refine ⟨hRootAcc, hPin, hDer, hHolds, fun s hEq => ?_⟩
  rw [hEq] at hDer
  have hValid : sem.DynamicLinkValid s := _root_.Aggr.aggrDerivation19_dynamicLink_sound hDer
  exact ⟨hValid,
    fun α β encode R x y hEnc hBridge =>
      Ix.DynamicLink.reify_accepted_eval_trace (hDLTrace s hValid) hEnc hBridge,
    fun α encode P x hEnc hBridge =>
      Ix.DynamicLink.reify_accepted_prop_trace (hDLTrace s hValid) hEnc hBridge⟩

/-- Deterministic lift from `CompiledAggrStepWitness` to Shape-18
`QromAggrLinkedCheckEnvConclusion`. -/
theorem qromAggrLinkedCheckEnvConclusion_of_stepWitness
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x)
    {sourceA : Generic.Source Fp} {entryA : String} {a b : Digest8}
    {w : AggregatePure.AggrStepWitness}
    (hw : CompiledAggrStepWitness sourceA entryA a b w) :
    QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA a b := by
  refine ⟨w, hw, fun ctx t hrootEq hsub hcov hadm => ?_⟩
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  obtain ⟨hRootAcc, hPin, hDer, hHolds⟩ :=
    AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm
  refine ⟨hRootAcc, hPin, hDer, hHolds, fun bL S Ax Linked hEq => ?_⟩
  rw [hEq] at hDer
  exact _root_.Aggr.aggrDerivation19_linked_checkEnv_sound hWf hStep hDer

end DeterministicQromLifts

/-! ### Private Setup Bundling Helpers (Driver IxVM & Frontend) -/

section PrivateSetups

private theorem strictOk_parts_outerQrom {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true :=
  strictOk_parts_opt_cdb hStrict

private theorem compiledIxVMKeyPin_facts_outerQrom
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

private theorem programLink_of_cert_exact_outerQrom
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

private theorem verifiedIxVMProgram_cast_outerQrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem verifiedFrontendProgram_cast_outerQrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₂) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem constraintsPlainOk_of_keyedPlainOk_outerQrom
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false) :
    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true := by
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedPlainOk, hfam] at hplain
  exact hplain

private theorem lookupRows_lt_of_aiurProfile_outerQrom
    {key : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hbs : Pinned.pinnedBuild key = some sys)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) (Pinned.aiurProfile key).bounds.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  have hlt := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) hlt

private theorem lookupRows_lt_of_ixVm2p23_outerQrom
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : IxVm2p23_4096ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [Cryptix.CertiFRI.Exec.Stark.rowItemBound, Cryptix.CertiFRI.Stark.BatchBounds.toBounds] at hitem
  omega

private theorem lookupRows_lt_of_aggr2p22_outerQrom
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : Aggr2p22_16ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [Cryptix.CertiFRI.Exec.Stark.rowItemBound, Cryptix.CertiFRI.Stark.BatchBounds.toBounds] at hitem
  omega

private structure DriverIxVMSetup
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (cert : CompiledCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray)
    (PinFacts : Prop := IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : PinFacts
  hClaimLen : ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key)
  hImported : (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    false true = true
  L : ProgramLink l.prepared.environment.source l.entry key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    entryIdx (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

private theorem exists_driverIxVMSetup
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true) :
    Nonempty (DriverIxVMSetup rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
  have hGate := (strictOk_parts_outerQrom hStrict).1
  have hPtrEq := (strictOk_parts_outerQrom hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_outerQrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_outerQrom hb hex hk hsys (rootFactsFields16_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
      (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq) hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgram_cast_outerQrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_outerQrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod
    hPinFacts := hfacts.1
    hClaimLen := hfacts.2.1
    hImported := hfacts.2.2
    L := L
    hProgL := hProgL
    hUnit := hLUnit
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
    hplainC := hplainC
    hbs := hbs
    hcpow := hcpow }⟩

private theorem exists_driverIxVMSetup_fused_stream_fromExport_perChip
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (DriverIxVMSetup rowCap l pc.cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
      (IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
        pinnedPkgDigest pinnedVkDigest)) := by
  have hElim : l.byteListElimFired = true :=
    (IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨pc.cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  obtain ⟨hfacts, hclaimLen, himported, hcommit, L, hLres, hLcert⟩ :=
    compiled_package_sound_fromExport_per_chip hb hk hsys hdec hfixed
      (rootFactsFields16_of_checks hroot') hpin
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    ((IxCC.AiurBackend.StreamBindings.guardedLinked_of_check hLinked).sound
      hCut hClock.1 hClock.2.1 hClock.2.2)
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry pc.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgram_cast_outerQrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_outerQrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod
    hPinFacts := hfacts
    hClaimLen := hclaimLen
    hImported := himported
    L := L
    hProgL := hProgL
    hUnit := hLUnit
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
    hplainC := hplainC
    hbs := hbs
    hcpow := hcpow }⟩

private structure FrontendSetup
    (rowCapF : Nat) {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray) where
  hPinFacts : IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF
  hClaimLen : ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyF)
  hImported : (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    false true = true
  LF : ProgramLink cF.linked.prepared.environment.source cF.publicEntry keyF sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    entryIdxF (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
    cF.linked.prepared.environment.source cF.publicEntry
    (fun d => (List.ofFn d).map .field) LF.cert
  hUnit : LF.result = .tuple []
  hfixedOk : sysF.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysF = true
  hbs : Pinned.pinnedBuild keyF = some sysF
  hcpow : sysF.fri.commitPowBits ≤ 32

private theorem exists_frontendSetup
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true) :
    Nonempty (FrontendSetup rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF) := by
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hfactsF := compiledIxVMKeyPin_facts_outerQrom hsysF hdecF hfixedF hpinF
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_outerQrom hbF hexF hkF hsysF (rootFactsFields16_of_checks hrootF')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields16_of_checks_result hrootF')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgram_cast_outerQrom hLcertF hProgF0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_outerQrom hsysF hcommitF hplainF hfixedF
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'
  cases hsysF'
  obtain ⟨_, _, _, hcpowF, _, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  exact ⟨{
    hPinFacts := hfactsF.1
    hClaimLen := hfactsF.2.1
    hImported := hfactsF.2.2
    LF := LF
    hProgF := hProgF
    hUnit := hLUnitF
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmF).1
    hplainC := hplainCF
    hbs := hbsF
    hcpow := hcpowF }⟩

end PrivateSetups

/-! ## Section 3: Single-Shared-QRO Multi-Arity EP1 Outer STARK + Compiled `IxVM` (2-Circuit) &
    `Frontend → Compiled IxVM + EP1 Outer STARK` (3-Circuit) Headlines -/

section Ep1OuterCompiledIxVMQrom

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV :
    groupedCallDepth rowCapV
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV :
    checkStaticHfuelParametric false rowCapV fuelEraseMinV
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlopeV bindSlackV
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        rowCapV)
      0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-! ### 3A. 2-Circuit Single-Shared-QRO: Compiled `IxVM` (`VSet.{u}`) + Multi-Arity EP1 Outer STARK -/

/-- **2-Circuit Single-Shared-QRO Full-Cap (`~61.0b`, clearing `2^{-61}`) Compiled `IxVM` (`VSet.{u}`)
+ EP1 Balanced Outer Mirror (`OuterMirrorLenientHolds`):**
Under ONE shared ideal-sponge + Merkle QRO `H : TwoCircuitSpongeQuery sysO BO sysV BV →
PinnedSpongeAns`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO `BatchLogDegLE`, ZERO external
`hMirror`, and `strictOk = true`. -/
theorem compiled_ixvm_ep1_balanced_outer_mirror_qrom61_strict_withCap
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hretO : retainedOkB retainedNamesRec LO.cert = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterMirrorLenientHolds (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterMirrorLenientHolds (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    ((le_max_left _ _).trans hslots)
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom61_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hQV_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  exact hNot ⟨outerMirrorLenientHolds_of_qrom_ep1_fieldBase LO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Single-Shared-QRO Concrete `~63.5b` (`Ep1V6OuterRecShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Compiled `IxVM` (`VSet.{u}`) + EP1 Outer Mirror (`OuterMirrorLenientHolds`):**
ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO static `hk` on EP1, ZERO external `hMirror`. -/
theorem compiled_ixvm_ep1_outerRec_outer_mirror_qrom63_5_strict_withCap
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hretO : retainedOkB retainedNamesRec LO.cert = true)
    (hshapeO : Ep1V6OuterRecShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterMirrorLenientHolds (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterMirrorLenientHolds (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hO := ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  exact hNot ⟨outerMirrorLenientHolds_of_qrom_ep1_fieldBase LO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Single-Shared-QRO Full-Cap (`~61.0b`) Constructive Bridge-Free `LeanTiling2V1`
Option C (`SingleCircuit`, UNGUARDED) + Compiled `IxVM` (`VSet.{u}`):**
ZERO `OuterTiling2SingleMirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO `BatchLogDegLE`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    ((le_max_left _ _).trans hslots)
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom61_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hQV_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Single-Shared-QRO Full-Cap (`~61.0b`) Constructive Bridge-Free `LeanTiling2V1`
Option B (`MixedCompact`, strict `fixedActiveOk`) + Compiled `IxVM` (`VSet.{u}`):**
ZERO `OuterTiling2MixedMirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO `BatchLogDegLE`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_mixed_strict_narrow_qrom61_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    ((le_max_left _ _).trans hslots)
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom61_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hfixAct, hQV_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  exact hNot ⟨outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hfixAct hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Constructive Bridge-Free `LeanTiling2V1` Option C (`SingleCircuit`) +
Compiled `IxVM` (`VSet.{u}`):** ZERO `OuterTiling2SingleMirrorBridge`, ZERO `balanceKeyOk`,
ZERO `statementOk`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2MixedShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Constructive Bridge-Free `LeanTiling2V1` Option B (`MixedCompact`, strict
`fixedActiveOk`) + Compiled `IxVM` (`VSet.{u}`):** ZERO `OuterTiling2MixedMirrorBridge`,
ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2MixedShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hO := ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hfixAct, hQV_acc, hDegV, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  exact hNot ⟨outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hfixAct hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Full-Cap (`~61.0b`) Constructive Bridge-Free
`LeanTiling2V1` Option C (`SingleCircuit`) + Compiled `IxVM` Two-Run (`IxVMTwoRunConclusion
VSet.{u}`):**
uses `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two` on `sysV` so the two compiled-IxVM
runs (`attemptB`, `attemptA` — e.g. `Binding + Check`/`CheckEnv`) incur ZERO extra factor-of-2
union-bound loss! -/
theorem compiled_ixvm_two_run_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          ∃ dB dA : Digest16,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    ((le_max_left _ _).trans hslots)
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptB attemptA
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom61_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hQB_acc, hQA_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hFBB := Classical.byContradiction fun hnb =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
  have hFBA := Classical.byContradiction fun hna =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
  have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQB_acc.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQA_acc.2.1) hclA hFBA
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} cB cA⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape +
IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) Constructive Bridge-Free `LeanTiling2V1` Option C
+ Compiled `IxVM` Two-Run (`IxVMTwoRunConclusion VSet.{u}`):** ZERO factor-of-2 loss on `sysV`! -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ dB dA : Digest16,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptB attemptA
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBB := Classical.byContradiction fun hnb =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
  have hFBA := Classical.byContradiction fun hna =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
  have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQB_acc.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQA_acc.2.1) hclA hFBA
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} cB cA⟩

/-! ### 3B. 3-Circuit Single-Shared-QRO: `Frontend → IxonLite → Compiled IxVM + EP1 Outer STARK` -/

section FrontendIxVMEp1Qrom

variable
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF
  hDepthCapF hHfuelF hTF

/-- **3-Circuit Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `Frontend (verifyElabIxonLitePure) →
IxonLite → Compiled IxVM + EP1 Balanced Outer Mirror (`OuterMirrorLenientHolds`):**
composes Frontend, Compiled `IxVM`, and EP1 Balanced Outer STARK over ONE shared standard QRO
`H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns` with ZERO `balanceKeyOk`,
ZERO `statementOk`, and ZERO `BatchLogDegLE`. -/
theorem compiled_frontend_ixvm_ep1_balanced_outer_mirror_qrom61_5_strict_withCap
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hretO : retainedOkB retainedNamesRec LO.cert = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BF BV BO
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ dF dV : Digest16,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterMirrorLenientHolds (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterMirrorLenientHolds (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetup cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_threeCircuitStepMax_1 BF BV BO)
    (le_threeCircuitChunkMax_1 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_threeCircuitStepMax_2 BF BV BO)
    (le_threeCircuitChunkMax_2 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_threeCircuitStepMax_3 BF BV BO)
    (le_threeCircuitChunkMax_3 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans (le_max_right _ _)).trans hslots)
  refine (three_circuit_combine_outer s₀ sysF sysV sysO TF TV TO BF BV BO hF hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQF_acc, hQV_acc, hQO_acc, dF, dV, hclF, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf =>
    hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    outerMirrorLenientHolds_of_qrom_ep1_fieldBase LO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Circuit Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `Frontend (verifyElabIxonLitePure) →
IxonLite → Compiled IxVM + Constructive Bridge-Free `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `OuterTiling2SingleMirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`! -/
theorem compiled_frontend_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_5_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BF BV BO
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ dF dV : Digest16,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetup cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_threeCircuitStepMax_1 BF BV BO)
    (le_threeCircuitChunkMax_1 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_threeCircuitStepMax_2 BF BV BO)
    (le_threeCircuitChunkMax_2 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_threeCircuitStepMax_3 BF BV BO)
    (le_threeCircuitChunkMax_3 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans (le_max_right _ _)).trans hslots)
  refine (three_circuit_combine_outer s₀ sysF sysV sysO TF TV TO BF BV BO hF hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQF_acc, hQV_acc, hQO_acc, dF, dV, hclF, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf =>
    hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Circuit Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` × 2 +
`Ep1V6OuterRecShape`, `BatchLogDegLE 23`) `Frontend → IxonLite → Compiled IxVM + EP1 Outer Mirror`:**
ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO static `hk` on EP1! -/
theorem compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap
    {BF BV BO : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hretO : retainedOkB retainedNamesRec LO.cert = true)
    (hshapeO : Ep1V6OuterRecShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BF BV BO
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ dF dV : Digest16,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterMirrorLenientHolds (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterMirrorLenientHolds (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetup cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_threeCircuitStepMax_1 BF BV BO)
    (le_threeCircuitChunkMax_1 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BF BV BO)
    (le_threeCircuitChunkMax_2 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BF BV BO)
    (le_threeCircuitChunkMax_3 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_outer s₀ sysF sysV sysO TF TV TO BF BV BO hF hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQO_acc, hDegO, dF, dV, hclF, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf =>
    hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeF hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    outerMirrorLenientHolds_of_qrom_ep1_fieldBase LO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Circuit Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` × 2 +
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) `Frontend → IxonLite → Compiled IxVM + Constructive
Bridge-Free `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `OuterTiling2SingleMirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO static `hk`! -/
theorem compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap
    {BF BV BO : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BF BV BO
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ dF dV : Digest16,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetup cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_threeCircuitStepMax_1 BF BV BO)
    (le_threeCircuitChunkMax_1 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BF BV BO)
    (le_threeCircuitChunkMax_2 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BF BV BO)
    (le_threeCircuitChunkMax_3 sysF BF sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysF sysV sysO)
    (threeKeygenComp sysF sysV sysO TF TV TO BF BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysF sysV sysO TF TV TO BF BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_outer s₀ sysF sysV sysO TF TV TO BF BV BO hF hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQO_acc, hDegO, dF, dV, hclF, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysF sysV sysO TF TV TO BF BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf =>
    hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeF hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

end FrontendIxVMEp1Qrom

/-! ## Section 4: Post-Quantum Standard-QRO 2-Key (`kA` Compiled Aggregator + `kV` Compiled `IxVM`) &
    3-Key (`+ Frontend` / `+ EP1 Outer STARK`) `Catalog` / `DynamicLink` / `LinkedCheckEnv`
    Composition (ZERO `ChildKnowledgeAfter`!) -/

section MultiCircuitAggrQrom

variable
  {sourceA : Generic.Source Fp} {entryA : String}
  {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-! ### 4A. Unified Parametric 2-Key (`kA` + `kV` Two-Run) Engines (Full-Cap `~61.0b` & Concrete `~63.5b`) -/

private theorem twoKey_aggr_ixvm_twoRun_qrom61_core
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (AggrConcl aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_twoCircuitStepMax_1 BA BV)
    (le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (le_twoCircuitRowMax_1 sysA sysV)
    (twoKeygenComp sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
    hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_twoCircuitStepMax_2 BA BV)
    (le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (le_twoCircuitRowMax_2 sysA sysV)
    (twoKeygenComp sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptV
  refine (two_circuit_combine_outer s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans
    (qrom61_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQA_acc, hQB_acc, hQV_acc, aDig, bDig, dB, dV, hclA, hclB, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna =>
    hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBB := Classical.byContradiction fun hnb =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQV_acc.1, hQV_acc.2.1, Or.inl hnb⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQV_acc.1, hQV_acc.2.1, Or.inr hnv⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aiurProfile_outerQrom hbsA hQA_acc.2.1) hclA hFBA
  have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQB_acc.2.1) hclB hFBB
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} cB cV⟩

private theorem twoKey_aggr_ixvm_twoRun_qrom63_5_core
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (AggrConcl aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, _, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeA.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_twoCircuitStepMax_1 BA BV)
    (le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (le_twoCircuitRowMax_1 sysA sysV)
    (twoKeygenComp sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BA BV)
    (le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (le_twoCircuitRowMax_2 sysA sysV)
    (twoKeygenComp sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV
    attemptB attemptV
  refine (two_circuit_combine_outer s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, hclA, hclB, hclV, hNot⟩ :=
    hBad
  have hrun := run_twoKeygenComp s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna =>
    hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBB := Classical.byContradiction fun hnb =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQV_acc.1, hQV_acc.2.1, hDegV, Or.inl hnb⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQV_acc.1, hQV_acc.2.1, hDegV, Or.inr hnv⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_outerQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQB_acc.2.1) hclB hFBB
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} cB cV⟩

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM`
Two-Run (`IxVMTwoRunConclusion VSet.{u}`) Headline (ZERO `ChildKnowledgeAfter`!):**
composes the compiled aggregator (`kA`) with two-run compiled `IxVM` (`kV`, zero extra factor-of-2
loss on `sysV` via `shared_two`!) over ONE shared standard QRO `H`. -/
theorem compiled_ixvm_aggr_catalog_vset_qrom61_strict_withCap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) :=
  twoKey_aggr_ixvm_twoRun_qrom61_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM` Two-Run Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_catalog_vset_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) :=
  twoKey_aggr_ixvm_twoRun_qrom63_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y`
& `PropSound → P x`) + Compiled `IxVM` Two-Run (`IxVMTwoRunConclusion VSet.{u}`) Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_dynamicLink_vset_qrom61_strict_withCap
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) :=
  twoKey_aggr_ixvm_twoRun_qrom61_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-17 `DynamicLink` (DLCs) + Compiled `IxVM` Two-Run Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_dynamicLink_vset_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) :=
  twoKey_aggr_ixvm_twoRun_qrom63_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` +
Compiled `IxVM` Two-Run (`IxVMTwoRunConclusion VSet.{u}`) Headline (ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_linkedCheckEnv_vset_qrom61_strict_withCap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) :=
  twoKey_aggr_ixvm_twoRun_qrom61_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` + Compiled `IxVM` Two-Run Headline
(ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_linkedCheckEnv_vset_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dV dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) :=
  twoKey_aggr_ixvm_twoRun_qrom63_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-! ### 4B. 3-Key Single-Shared-QRO: `Frontend → IxonLite → Compiled IxVM + Compiled Aggregator` -/

section FrontendIxVMAggrQrom

variable
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF
  hDepthCapF hHfuelF hTF

private theorem threeKey_frontend_ixvm_aggr_qrom61_5_core
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := threeCircuitStepMax BF BV BA
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysA BA
    let rowMax := threeCircuitRowMax sysF sysV sysA
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (attemptF attemptV attemptA : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧ AggrConcl aDig bDig))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧ AggrConcl aDig bDig))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetup cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA hQF hQV hQA hNvF hNvV hNvA attemptF attemptV attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_threeCircuitStepMax_1 BF BV BA)
    (le_threeCircuitChunkMax_1 sysF BF sysV BV sysA BA)
    (le_threeCircuitRowMax_1 sysF sysV sysA)
    (threeKeygenComp sysF sysV sysA TF TV TA BF BV BA) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysF sysV sysA TF TV TA BF BV BA)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysF sysV sysA TF TV TA BF BV BA H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_threeCircuitStepMax_2 BF BV BA)
    (le_threeCircuitChunkMax_2 sysF BF sysV BV sysA BA)
    (le_threeCircuitRowMax_2 sysF sysV sysA)
    (threeKeygenComp sysF sysV sysA TF TV TA BF BV BA) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysF sysV sysA TF TV TA BF BV BA)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysF sysV sysA TF TV TA BF BV BA H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_threeCircuitStepMax_3 BF BV BA)
    (le_threeCircuitChunkMax_3 sysF BF sysV BV sysA BA)
    (le_threeCircuitRowMax_3 sysF sysV sysA)
    (threeKeygenComp sysF sysV sysA TF TV TA BF BV BA) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysF sysV sysA TF TV TA BF BV BA)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysF sysV sysA TF TV TA BF BV BA H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 hQA hNvA attemptA
  refine (three_circuit_combine_outer s₀ sysF sysV sysA TF TV TA BF BV BA hF hV hA fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQF_acc, hQV_acc, hQA_acc, dF, dV, aDig, bDig, hclF, hclV, hclA, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysF sysV sysA TF TV TA BF BV BA H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf =>
    hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBA := Classical.byContradiction fun hna =>
    hcon.2.2 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aiurProfile_outerQrom hbsA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl, hLiftA hw⟩

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM +
Compiled Aggregator` Shape-16 `Catalog` (`.ixc`) Headline (ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := threeCircuitStepMax BF BV BA
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysA BA
    let rowMax := threeCircuitRowMax sysF sysV sysA
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (attemptF attemptV attemptA : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_frontend_ixvm_aggr_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA cF hbudF hbF hexF hkF hsysF hdecF hkeyF
    hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM +
Compiled Aggregator` Shape-17 `DynamicLink` (DLCs) Headline (ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := threeCircuitStepMax BF BV BA
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysA BA
    let rowMax := threeCircuitRowMax sysF sysV sysA
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (attemptF attemptV attemptA : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_frontend_ixvm_aggr_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA cF hbudF hbF hexF hkF hsysF hdecF hkeyF
    hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM +
Compiled Aggregator` Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := threeCircuitStepMax BF BV BA
    let chunkMax := threeCircuitChunkMax sysF BF sysV BV sysA BA
    let rowMax := threeCircuitRowMax sysF sysV sysA
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (attemptF attemptV attemptA : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTA) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_frontend_ixvm_aggr_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA cF hbudF hbF hexF hkF hsysF hdecF hkeyF
    hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end FrontendIxVMAggrQrom

/-! ### 4C. 3-Key Full-Stack Single-Shared-QRO: Compiled `IxVM` + Compiled Aggregator +
    Constructive Bridge-Free EP1 `LeanTiling2V1` Outer STARK (`Catalog` / `DynamicLink` / `LinkedCheckEnv`) -/

section FullStackIxVMAggrEp1Qrom

variable
  {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
  (hTO : fixedTraceOk sysO TO = true)

include LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO

private theorem threeKey_ixvm_aggr_ep1_qrom61_5_core
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (AggrConcl aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1
  refine ⟨SV.hMod, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans (le_max_right _ _)).trans hslots)
  refine (three_circuit_combine_outer s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQA_acc, hQV_acc, hQO_acc, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna =>
    hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aiurProfile_outerQrom hbsA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_outerQrom SV.hbs hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

private theorem threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (AggrConcl aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, _, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeA.hadm).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_outer s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna =>
    hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_outerQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Key Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled `IxVM` + Compiled
Aggregator (Shape-16 `Catalog`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C Headline
(ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_ixvm_aggr_ep1_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **3-Key Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled `IxVM` + Compiled
Aggregator (Shape-17 `DynamicLink`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_ixvm_aggr_ep1_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **3-Key Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled `IxVM` + Compiled
Aggregator (Shape-18 Linked `CheckEnv`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  threeKey_ixvm_aggr_ep1_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **3-Key Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22_16ShShape +
IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled `IxVM` + Compiled Aggregator
(Shape-16 `Catalog`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C Headline (ZERO
`ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO
    hTO hshapeA hshapeV hshapeO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **3-Key Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22_16ShShape +
IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled `IxVM` + Compiled Aggregator
(Shape-17 `DynamicLink`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C Headline (ZERO
`ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO
    hTO hshapeA hshapeV hshapeO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **3-Key Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22_16ShShape +
IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled `IxVM` + Compiled Aggregator
(Shape-18 Linked `CheckEnv`) + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C Headline
(ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    c23V hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
    hTV linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO
    hTO hshapeA hshapeV hshapeO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end FullStackIxVMAggrEp1Qrom

end MultiCircuitAggrQrom

end Ep1OuterCompiledIxVMQrom

/-! ### 4D. Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Outer & Full-Stack Standard-QRO
Capstones (`buildFromExportPerChip`, `formalKeyOfCertPerChip`, `checkCompiledIxVMKeyPinPerChip`,
`CertifiedIxVMLinkedBelowStream`, ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`) -/

section Ep1OuterCompiledIxVMQromPerChip

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true true profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true)
  (hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfgV : PerChipConfig}
  {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV}
  {entryIdxV : Nat} {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCapV
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV)
  (hHfuelV :
    checkStaticHfuelParametric true rowCapV fuelEraseMinV
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlopeV bindSlackV
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        rowCapV)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
  hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Shipped Per-Chip Fused + Stream-Eliminated 2-Circuit Single-Shared-QRO Concrete `~63.5b`
(`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) Constructive Bridge-Free
`LeanTiling2V1` Option C (`SingleCircuit`) + Compiled `IxVM-C` (`VSet.{u}`):**
ZERO `OuterTiling2SingleMirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO static `hk`! -/
theorem compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dV : Digest16,
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup_fused_stream_fromExport_perChip hFrontDrvV hLinkDrvV hStrictV
    hBindV hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
      SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated 2-Circuit Three-Attempt Single-Shared-QRO Concrete
`~63.5b` (`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) Constructive
Bridge-Free `LeanTiling2V1` Option C + Compiled `IxVM-C` Two-Run (`IxVMTwoRunConclusion VSet.{u}`):**
ZERO factor-of-2 loss on `sysV`! -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ dB dA : Digest16,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup_fused_stream_fromExport_perChip hFrontDrvV hLinkDrvV hStrictV
    hBindV hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_twoCircuitStepMax_1 BO BV)
    (le_twoCircuitChunkMax_1 sysO BO sysV BV)
    (le_twoCircuitRowMax_1 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.fst _
    (queryBound_twoKeygenComp_1 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.fst (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQO hNvO attemptO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BO BV)
    (le_twoCircuitChunkMax_2 sysO BO sysV BV)
    (le_twoCircuitRowMax_2 sysO sysV)
    (twoKeygenComp sysO sysV TO TV BO BV) (default, default) Prod.snd _
    (queryBound_twoKeygenComp_2 sysO sysV TO TV BO BV)
    (fun H => congrArg Prod.snd (run_twoKeygenComp s₀ sysO sysV TO TV BO BV H))
    hfslots ((le_max_right _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptB attemptA
  refine (two_circuit_combine_outer s₀ sysO sysV TO TV BO BV hO hV fun H a hBad => ?_).trans
    (qrom63_5_two_term_le_max_outer (by positivity) (by positivity))
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA, hNot⟩ := hBad
  have hrun := run_twoKeygenComp s₀ sysO sysV TO TV BO BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBO := Classical.byContradiction fun hno =>
    hcon.1 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hFBB := Classical.byContradiction fun hnb =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
  have hFBA := Classical.byContradiction fun hna =>
    hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
  have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQB_acc.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQA_acc.2.1) hclA hFBA
  exact hNot ⟨outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO,
    ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} cB cA⟩

section FullStackIxVMAggrEp1QromPerChip

variable
  {sourceA : Generic.Source Fp} {entryA : String}
  {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)
  {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
  (LO : OuterTiling2SingleLink sysO TO)
  (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
  (hmO : Refine.Outer.NarrowRec.Matches prepO)
  (hsrcO : LO.base.source = prepO.environment.source)
  {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prepO.environment.assembly.instances}
  (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
  (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
  (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
  (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
  (hTO : fixedTraceOk sysO TO = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA
  LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO

private theorem threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {a b : Digest8} {w : AggregatePure.AggrStepWitness},
      CompiledAggrStepWitness sourceA entryA a b w → AggrConcl a b) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (AggrConcl aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetup_fused_stream_fromExport_perChip hFrontDrvV hLinkDrvV hStrictV
    hBindV hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, _, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeA.hadm).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenComp_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threeKeygenComp_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenComp sysA sysV sysO TA TV TO BA BV BO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threeKeygenComp_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2) (run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_outer s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO fun H a hBad => ?_).trans_eq
    (by push_cast; ring)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := run_threeKeygenComp s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna =>
    hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv =>
    hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO := Classical.byContradiction fun hno =>
    hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_outerQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u} SV.L SV.hProgL
    SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_outerQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated 3-Key Full-Stack Single-Shared-QRO Concrete
`64.0b`-per-term (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`,
`BatchLogDegLE 23`) Compiled `IxVM-C` + Compiled Aggregator (Shape-16 `Catalog`) + Constructive
Bridge-Free EP1 `LeanTiling2V1` Option C Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV
    hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeA hshapeV hshapeO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **Shipped Per-Chip Fused + Stream-Eliminated 3-Key Full-Stack Single-Shared-QRO Concrete
`64.0b`-per-term (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`,
`BatchLogDegLE 23`) Compiled `IxVM-C` + Compiled Aggregator (Shape-17 `DynamicLink`) + Constructive
Bridge-Free EP1 `LeanTiling2V1` Option C Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV
    hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeA hshapeV hshapeO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **Shipped Per-Chip Fused + Stream-Eliminated 3-Key Full-Stack Single-Shared-QRO Concrete
`64.0b`-per-term (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`,
`BatchLogDegLE 23`) Compiled `IxVM-C` + Compiled Aggregator (Shape-18 Linked `CheckEnv`) +
Constructive Bridge-Free EP1 `LeanTiling2V1` Option C Headline (ZERO `ChildKnowledgeAfter`,
ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bL Ax Linked x, sem.Checked bL Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
                 IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) :=
  threeKey_ixvm_aggr_ep1_tiling2_single_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV
    hRunTransV hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeA hshapeV hshapeO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end FullStackIxVMAggrEp1QromPerChip

end Ep1OuterCompiledIxVMQromPerChip

/-! ## Section 5: Mechanical `#guard_msgs` Axiom Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Fast_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Fast_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Compact_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Compact_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Balanced_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Balanced_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.outerMirrorLenientHolds_of_qrom_ep1_fieldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenientHolds_of_qrom_ep1_fieldBase

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiledAggrStepWitness_of_qrom_shared_fieldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledAggrStepWitness_of_qrom_shared_fieldBase

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.qromAggrCatalogConclusion_of_stepWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qromAggrCatalogConclusion_of_stepWitness

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.qromAggrDynamicLinkConclusion_of_stepWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qromAggrDynamicLinkConclusion_of_stepWitness

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.qromAggrLinkedCheckEnvConclusion_of_stepWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qromAggrLinkedCheckEnvConclusion_of_stepWitness

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_balanced_outer_mirror_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_outer_mirror_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_outerRec_outer_mirror_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_outerRec_outer_mirror_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_balanced_tiling2_mixed_strict_narrow_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_mixed_strict_narrow_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_balanced_outer_mirror_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_ep1_balanced_outer_mirror_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_catalog_vset_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_catalog_vset_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_catalog_vset_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_catalog_vset_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_dynamicLink_vset_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_dynamicLink_vset_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_dynamicLink_vset_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_dynamicLink_vset_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_linkedCheckEnv_vset_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_linkedCheckEnv_vset_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_linkedCheckEnv_vset_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_linkedCheckEnv_vset_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip

end Refine.EndToEnd.CompiledIxVMOuterQrom
