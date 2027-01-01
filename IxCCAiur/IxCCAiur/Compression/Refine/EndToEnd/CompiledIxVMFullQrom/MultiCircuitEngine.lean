import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.IxVM.PartitionGlue

/-!
# Full-Stack QRO Multi-Circuit Engine, `*_shared_many` Engines, & Shared Setups

Submodule 1 of `Refine.EndToEnd.CompiledIxVMFullQrom`:
- Section 1: Generalized multi-circuit dominating domains (`FourCircuitSpongeQuery`,
  `MultiCircuitSpongeQuery`, `MultiHopWithInnerSpongeQuery`, `MultiHopWithTwoInnerSpongeQuery`),
  multi-keygen combinators, and zero-factor-of-`m`-loss `*_shared_many` standard-QRO engines.
- Section 2A: Pure deterministic `ShardedTopo` gluing bridge
  (`shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered`).
- Section 2B: Internal driver & frontend setup packaging (`Internal.DriverIxVMSetupFull`,
  `Internal.FrontendSetupFull`, `Internal.exists_*`, `Internal.lookupRows_lt_*`).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFullQrom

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
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound CompiledAggrStepWitness)
open IxCCAiur.IxVM.AxiomsTreeSemantics (ClaimBytesCollision)
open Refine.EndToEnd.CompiledIxVMAggrE2E (ShardedPartitionGluedOutcome)
open Refine.EndToEnd.CompiledIxVMOuterE2E (OuterTiling2NarrowMirrorLenientHolds)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom

universe u


/-! ## Section 1: Generalized Multi-Circuit Domains & Zero-Loss `m`-Attempt Shared-QRO Engines -/

section MultiCircuitDomains

/-! ### 1A. Four-Circuit Dominating Domain -/

/-- Joint four-circuit sponge step bound dominating `(B₁, B₂, B₃, B₄)`. -/
def fourCircuitStepMax (B₁ B₂ B₃ B₄ : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps B₁.toBounds 32)
    (max (pinnedSpongeMaxSteps B₂.toBounds 32)
      (max (pinnedSpongeMaxSteps B₃.toBounds 32) (pinnedSpongeMaxSteps B₄.toBounds 32)))

/-- Joint four-circuit sponge chunk bound dominating `((sys₁, B₁), ..., (sys₄, B₄))`. -/
def fourCircuitChunkMax
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32)
    (max (pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32)
      (max (pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32)
        (pinnedSpongeChunkMax sys₄ B₄.toBounds 3 32)))

/-- Joint four-circuit Merkle row-width bound dominating `(sys₁, sys₂, sys₃, sys₄)`. -/
def fourCircuitRowMax (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sys₁ 3 3)
    (max (pinnedSpongeRowMax sys₂ 3 3)
      (max (pinnedSpongeRowMax sys₃ 3 3) (pinnedSpongeRowMax sys₄ 3 3)))

/-- Unified finite ideal-sponge + Merkle query domain shared by four distinct pinned STARK
circuits `(sys₁, B₁)`, `(sys₂, B₂)`, `(sys₃, B₃)`, and `(sys₄, B₄)`. -/
abbrev FourCircuitSpongeQuery
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) : Type :=
  SharedSpongeQuery (fourCircuitStepMax B₁ B₂ B₃ B₄)
    (fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄)
    (fourCircuitRowMax sys₁ sys₂ sys₃ sys₄)

theorem Internal.le_fourCircuitStepMax_1 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  Nat.le_max_left _ _

theorem Internal.le_fourCircuitStepMax_2 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_fourCircuitStepMax_3 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₃.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_fourCircuitStepMax_4 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₄.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_fourCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  Nat.le_max_left _ _

theorem Internal.le_fourCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_fourCircuitChunkMax_3 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_fourCircuitChunkMax_4 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₄ B₄.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_fourCircuitRowMax_1 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  Nat.le_max_left _ _

theorem Internal.le_fourCircuitRowMax_2 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_fourCircuitRowMax_3 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₃ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_fourCircuitRowMax_4 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₄ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-! ### 1B. Arbitrary `k`-Circuit & `k`-Hop + Inner Dominating Domains -/

/-- Joint `k`-circuit sponge step bound dominating `B : Fin k → BatchBounds`. -/
def multiCircuitStepMax {k : ℕ} (B : Fin k → BatchBounds) : ℕ :=
  Finset.univ.sup fun i => pinnedSpongeMaxSteps (B i).toBounds 32

/-- Joint `k`-circuit sponge chunk bound dominating `(sys i, B i)` over `Fin k`. -/
def multiCircuitChunkMax {k : ℕ}
    (sys : Fin k → System Goldilocks Digest) (B : Fin k → BatchBounds) : ℕ :=
  Finset.univ.sup fun i => pinnedSpongeChunkMax (sys i) (B i).toBounds 3 32

/-- Joint `k`-circuit Merkle row-width bound dominating `sys : Fin k → System`. -/
def multiCircuitRowMax {k : ℕ} (sys : Fin k → System Goldilocks Digest) : ℕ :=
  Finset.univ.sup fun i => pinnedSpongeRowMax (sys i) 3 3

/-- Unified finite ideal-sponge + Merkle query domain shared by an arbitrary family of `k`
pinned STARK circuits `(sys i, B i)`. -/
abbrev MultiCircuitSpongeQuery {k : ℕ}
    (sys : Fin k → System Goldilocks Digest) (B : Fin k → BatchBounds) : Type :=
  SharedSpongeQuery (multiCircuitStepMax B)
    (multiCircuitChunkMax sys B)
    (multiCircuitRowMax sys)

/-- Joint sponge step bound for 1 inner circuit `B_in` + `k` explicit outer hops `B_hops`. -/
def multiHopInnerStepMax {k : ℕ} (B_in : BatchBounds) (B_hops : Fin k → BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps B_in.toBounds 32) (multiCircuitStepMax B_hops)

/-- Joint sponge chunk bound for 1 inner circuit `(sys_in, B_in)` + `k` outer hops. -/
def multiHopInnerChunkMax {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sys_in B_in.toBounds 3 32) (multiCircuitChunkMax sys_hops B_hops)

/-- Joint Merkle row-width bound for 1 inner circuit `sys_in` + `k` outer hops `sys_hops`. -/
def multiHopInnerRowMax {k : ℕ}
    (sys_in : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sys_in 3 3) (multiCircuitRowMax sys_hops)

/-- Unified finite ideal-sponge + Merkle query domain shared by 1 inner circuit `(sys_in, B_in)`
and `k` explicit outer hop circuits `(sys_hops j, B_hops j)`. -/
abbrev MultiHopWithInnerSpongeQuery {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) : Type :=
  SharedSpongeQuery (multiHopInnerStepMax B_in B_hops)
    (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
    (multiHopInnerRowMax sys_in sys_hops)

/-- Joint sponge step bound for 2 inner circuits `(B₁, B₂)` + `k` explicit outer hops. -/
def multiHopTwoInnerStepMax {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps B₁.toBounds 32)
    (max (pinnedSpongeMaxSteps B₂.toBounds 32) (multiCircuitStepMax B_hops))

/-- Joint sponge chunk bound for 2 inner circuits + `k` explicit outer hops. -/
def multiHopTwoInnerChunkMax {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32)
    (max (pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32) (multiCircuitChunkMax sys_hops B_hops))

/-- Joint Merkle row-width bound for 2 inner circuits + `k` explicit outer hops. -/
def multiHopTwoInnerRowMax {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest)
    (sys_hops : Fin k → System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sys₁ 3 3)
    (max (pinnedSpongeRowMax sys₂ 3 3) (multiCircuitRowMax sys_hops))

/-- Unified finite ideal-sponge + Merkle query domain shared by 2 inner circuits
(`(sys₁, B₁)` compiled aggregator + `(sys₂, B₂)` compiled IxVM) and `k` explicit outer hops. -/
abbrev MultiHopWithTwoInnerSpongeQuery {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) : Type :=
  SharedSpongeQuery (multiHopTwoInnerStepMax B₁ B₂ B_hops)
    (multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops)
    (multiHopTwoInnerRowMax sys₁ sys₂ sys_hops)

theorem Internal.le_multiHopInnerStepMax_in {k : ℕ} (B_in : BatchBounds)
    (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B_in.toBounds 32 ≤ multiHopInnerStepMax B_in B_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopInnerStepMax_hop {k : ℕ} (B_in : BatchBounds)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeMaxSteps (B_hops j).toBounds 32 ≤ multiHopInnerStepMax B_in B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeMaxSteps (B_hops i).toBounds 32)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopInnerChunkMax_in {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys_in B_in.toBounds 3 32 ≤
      multiHopInnerChunkMax sys_in B_in sys_hops B_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopInnerChunkMax_hop {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeChunkMax (sys_hops j) (B_hops j).toBounds 3 32 ≤
      multiHopInnerChunkMax sys_in B_in sys_hops B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeChunkMax (sys_hops i) (B_hops i).toBounds 3 32)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopInnerRowMax_in {k : ℕ}
    (sys_in : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys_in 3 3 ≤ multiHopInnerRowMax sys_in sys_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopInnerRowMax_hop {k : ℕ}
    (sys_in : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) (j : Fin k) :
    pinnedSpongeRowMax (sys_hops j) 3 3 ≤ multiHopInnerRowMax sys_in sys_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeRowMax (sys_hops i) 3 3)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopTwoInnerStepMax_1 {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopTwoInnerStepMax_2 {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopTwoInnerStepMax_hop {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeMaxSteps (B_hops j).toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeMaxSteps (B_hops i).toBounds 32)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_multiHopTwoInnerChunkMax_1 {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopTwoInnerChunkMax_2 {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopTwoInnerChunkMax_hop {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeChunkMax (sys_hops j) (B_hops j).toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeChunkMax (sys_hops i) (B_hops i).toBounds 3 32)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_multiHopTwoInnerRowMax_1 {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  Nat.le_max_left _ _

theorem Internal.le_multiHopTwoInnerRowMax_2 {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_multiHopTwoInnerRowMax_hop {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest)
    (j : Fin k) :
    pinnedSpongeRowMax (sys_hops j) 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeRowMax (sys_hops i) 3 3)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Internal.le_twoCircuitStepMax_1 (B₁ B₂ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ twoCircuitStepMax B₁ B₂ := Nat.le_max_left _ _

theorem Internal.le_twoCircuitStepMax_2 (B₁ B₂ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ twoCircuitStepMax B₁ B₂ := Nat.le_max_right _ _

theorem Internal.le_twoCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤ twoCircuitChunkMax sys₁ B₁ sys₂ B₂ :=
  Nat.le_max_left _ _

theorem Internal.le_twoCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤ twoCircuitChunkMax sys₁ B₁ sys₂ B₂ :=
  Nat.le_max_right _ _

theorem Internal.le_twoCircuitRowMax_1 (sys₁ sys₂ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ twoCircuitRowMax sys₁ sys₂ := Nat.le_max_left _ _

theorem Internal.le_twoCircuitRowMax_2 (sys₁ sys₂ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ twoCircuitRowMax sys₁ sys₂ := Nat.le_max_right _ _

theorem Internal.le_threeCircuitStepMax_1 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ := Nat.le_max_left _ _

theorem Internal.le_threeCircuitStepMax_2 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_threeCircuitStepMax_3 (B₁ B₂ B₃ : BatchBounds) :
    pinnedSpongeMaxSteps B₃.toBounds 32 ≤ threeCircuitStepMax B₁ B₂ B₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_threeCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  Nat.le_max_left _ _

theorem Internal.le_threeCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_threeCircuitChunkMax_3 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds) :
    pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32 ≤ threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_threeCircuitRowMax_1 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ := Nat.le_max_left _ _

theorem Internal.le_threeCircuitRowMax_2 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Internal.le_threeCircuitRowMax_3 (sys₁ sys₂ sys₃ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₃ 3 3 ≤ threeCircuitRowMax sys₁ sys₂ sys₃ :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

/-! ### 1C. Probability Monotonicity, Finite-Index Union Bounds, & Multi-Keygen Combinators -/

theorem Internal.measProb_congr_pred_full {S : Type*} [Fintype S]
    {P Q : S → Prop} {dP : DecidablePred P} {dQ : DecidablePred Q}
    {ψ₁ ψ₂ : QState S} (hPQ : ∀ s, P s ↔ Q s) (hψ : ψ₁ = ψ₂) :
    @measProb S _ P dP ψ₁ = @measProb S _ Q dQ ψ₂ := by
  subst hψ
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · have hQ : Q s := (hPQ s).mp hP
    simp only [proj, hP, hQ, ↓reduceIte]
  · have hQ : ¬ Q s := mt (hPQ s).mpr hP
    simp only [proj, hP, hQ, ↓reduceIte]

theorem Internal.avg_measProb_mono_full {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q : (X → Y) → S → Prop} [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)]
    {ψ : (X → Y) → QState S}
    (hImp : ∀ H a, P H a → Q H a) {b : ℝ}
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b := by
  have hsum : ∑ H, measProb (P H) (ψ H) ≤ ∑ H, measProb (Q H) (ψ H) :=
    Finset.sum_le_sum fun H _ => measProb_mono (hImp H) (ψ H)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hb

private theorem avg_measProb_le_add_full {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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

private theorem avg_measProb_le_add3_full {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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
  have h23 := avg_measProb_le_add_full (P := fun H a => Q₂ H a ∨ Q₃ H a)
    (fun _ _ h => h) hb2 hb3
  have h123 := avg_measProb_le_add_full hImp hb1 h23
  linarith

private theorem avg_measProb_le_add4_full {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q₁ Q₂ Q₃ Q₄ : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q₁ H)] [∀ H, DecidablePred (Q₂ H)]
    [∀ H, DecidablePred (Q₃ H)] [∀ H, DecidablePred (Q₄ H)]
    {ψ : (X → Y) → QState S}
    (hImp : ∀ H a, P H a → Q₁ H a ∨ Q₂ H a ∨ Q₃ H a ∨ Q₄ H a) {b1 b2 b3 b4 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₁ H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₂ H) (ψ H) ≤ b2)
    (hb3 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₃ H) (ψ H) ≤ b3)
    (hb4 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₄ H) (ψ H) ≤ b4) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 + b3 + b4 := by
  classical
  have h234 := avg_measProb_le_add3_full (P := fun H a => Q₂ H a ∨ Q₃ H a ∨ Q₄ H a)
    (fun _ _ h => h) hb2 hb3 hb4
  have h1234 := avg_measProb_le_add_full hImp hb1 h234
  linarith

private theorem measProb_le_sum_fin {S : Type*} [Fintype S] :
    ∀ {k : ℕ} {PBad : S → Prop} {P : Fin k → S → Prop}
      [DecidablePred PBad] [∀ j, DecidablePred (P j)]
      (ψ : QState S),
      (∀ a, PBad a → ∃ j : Fin k, P j a) →
      measProb PBad ψ ≤ ∑ j : Fin k, measProb (P j) ψ
  | 0, PBad, _, _, _, ψ, hImp => by
    have hzero : measProb PBad ψ = 0 := by
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hnot : ¬ PBad s := fun h => Fin.elim0 (hImp s h).choose
      simp [proj, hnot]
    simp [hzero]
  | k + 1, PBad, P, _, _, ψ, hImp => by
    classical
    have hsplit : ∀ a, PBad a → P 0 a ∨ ∃ j : Fin k, P j.succ a := fun a h =>
      Fin.exists_fin_succ.mp (hImp a h)
    have hadd := measProb_le_add_of_imp hsplit ψ
    have hih := measProb_le_sum_fin (PBad := fun a => ∃ j : Fin k, P j.succ a)
      (P := fun j => P j.succ) ψ (fun _ h => h)
    rw [Fin.sum_univ_succ]
    exact hadd.trans (add_le_add (le_refl _) hih)

private theorem avg_measProb_le_sum_fin {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S] {k : ℕ}
    {PBad : (X → Y) → S → Prop} {P : Fin k → (X → Y) → S → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ j H, DecidablePred (P j H)]
    {ψ : (X → Y) → QState S} {b : Fin k → ℝ}
    (hImp : ∀ H a, PBad H a → ∃ j : Fin k, P j H a)
    (hb : ∀ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P j H) (ψ H) ≤ b j) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ H) ≤ ∑ j : Fin k, b j := by
  have hsum : ∑ H, measProb (PBad H) (ψ H) ≤ ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) := by
    calc ∑ H, measProb (PBad H) (ψ H)
        ≤ ∑ H, ∑ j : Fin k, measProb (P j H) (ψ H) :=
          Finset.sum_le_sum fun H _ => measProb_le_sum_fin (ψ H) (hImp H)
      _ = ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) := Finset.sum_comm
  calc (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ H)
      ≤ (1 / (Fintype.card (X → Y) : ℝ)) * ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P j H) (ψ H) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin k, b j := Finset.sum_le_sum fun j _ => hb j

theorem Internal.qrom61_two_term_le_max_full {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
      (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 61) ^ 2) := by
  have ha2 : a ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith [le_max_left a b]) (le_max_left a b)
  have hb2 : b ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith [le_max_right a b]) (le_max_right a b)
  have hstep :
      (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha2 (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb2 (by positivity)) (by norm_num))
  refine hstep.trans_eq ?_
  ring

theorem Internal.qrom63_5_two_term_le_max_full {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
      (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 127) := by
  have ha2 : (a / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith [le_max_left a b])
      (div_le_div_of_nonneg_right (le_max_left a b) (by positivity))
  have hb2 : (b / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith [le_max_right a b])
      (div_le_div_of_nonneg_right (le_max_right a b) (by positivity))
  have hstep :
      (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) +
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb2 (by norm_num))
  refine hstep.trans_eq ?_
  ring

noncomputable def Internal.singleKeygenCompFull {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedMats starkModel sys T))

theorem Internal.queryBound_singleKeygenCompFull {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (Internal.singleKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T).QueryBound (fixedRootQueries starkModel sys T) :=
  queryBound_compileComp _ _ (queryBound_merkleRootComp spongeIface _)

theorem Internal.run_singleKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (Internal.singleKeygenCompFull stepMax chunkMax rowMax sys T).run H =
      sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
  dsimp only [Internal.singleKeygenCompFull, sharedFixedRootH]
  rw [run_compileComp_eq _ _ H, run_merkleRootComp_eq,
    ← root_inputHasher_fixedMatsF s₀ starkModel sys T (sharedSpongeOracle stepMax chunkMax rowMax H)]

noncomputable def Internal.twoKeygenCompFull {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (B₁ B₂ : BatchBounds) :
    OracleComp (fun _ : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (Internal.singleKeygenCompFull (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
    (twoCircuitRowMax sys₁ sys₂) sys₁ T₁).bind fun d₁ =>
    (Internal.singleKeygenCompFull (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
      (twoCircuitRowMax sys₁ sys₂) sys₂ T₂).bind fun d₂ =>
      .pure (d₁, d₂)

theorem Internal.queryBound_twoKeygenCompFull_1 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (Internal.twoKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂) :=
  (Internal.queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    ((Internal.queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

theorem Internal.queryBound_twoKeygenCompFull_2 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (Internal.twoKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₁ T₁) :=
  (Internal.queryBound_twoKeygenCompFull_1 sys₁ sys₂ T₁ T₂ B₁ B₂).mono (by omega)

theorem Internal.run_twoKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (B₁ B₂ : BatchBounds)
    (H : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) :
    (Internal.twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (twoCircuitStepMax B₁ B₂)
          (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H,
       sharedFixedRootH s₀ sys₂ T₂ (twoCircuitStepMax B₁ B₂)
          (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H) := by
  simp [Internal.twoKeygenCompFull, OracleComp.run_bind, OracleComp.run_pure, Internal.run_singleKeygenCompFull s₀]

noncomputable def Internal.threeKeygenCompFull {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    OracleComp (fun _ : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (Internal.singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
    (threeCircuitRowMax sys₁ sys₂ sys₃) sys₁ T₁).bind fun d₁ =>
    (Internal.singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
      (threeCircuitRowMax sys₁ sys₂ sys₃) sys₂ T₂).bind fun d₂ =>
      (Internal.singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
        (threeCircuitRowMax sys₁ sys₂ sys₃) sys₃ T₃).bind fun d₃ =>
        .pure (d₁, d₂, d₃)

theorem Internal.queryBound_threeKeygenCompFull_1 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (Internal.threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃)) :=
  (Internal.queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (Internal.queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      ((Internal.queryBound_singleKeygenCompFull _ _ _ sys₃ T₃).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

theorem Internal.queryBound_threeKeygenCompFull_2 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (Internal.threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃)) :=
  (Internal.queryBound_threeKeygenCompFull_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

theorem Internal.queryBound_threeKeygenCompFull_3 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (Internal.threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₃ T₃ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂)) :=
  (Internal.queryBound_threeKeygenCompFull_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

theorem Internal.run_threeKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds)
    (H : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ → PinnedSpongeAns fslots slots width) :
    (Internal.threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₂ T₂ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₃ T₃ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H) := by
  simp [Internal.threeKeygenCompFull, OracleComp.run_bind, OracleComp.run_pure, Internal.run_singleKeygenCompFull s₀]

noncomputable def Internal.fourKeygenComp {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    OracleComp (fun _ : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest × Digest) :=
  let sM := fourCircuitStepMax B₁ B₂ B₃ B₄
  let cM := fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄
  let rM := fourCircuitRowMax sys₁ sys₂ sys₃ sys₄
  (Internal.singleKeygenCompFull sM cM rM sys₁ T₁).bind fun d₁ =>
    (Internal.singleKeygenCompFull sM cM rM sys₂ T₂).bind fun d₂ =>
      (Internal.singleKeygenCompFull sM cM rM sys₃ T₃).bind fun d₃ =>
        (Internal.singleKeygenCompFull sM cM rM sys₄ T₄).bind fun d₄ =>
          .pure (d₁, d₂, d₃, d₄)

theorem Internal.queryBound_fourKeygenComp_1 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (Internal.fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  ((Internal.queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (Internal.queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      (Internal.queryBound_singleKeygenCompFull _ _ _ sys₃ T₃).bind fun _ =>
        ((Internal.queryBound_singleKeygenCompFull _ _ _ sys₄ T₄).bind fun _ =>
          show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem Internal.queryBound_fourKeygenComp_2 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (Internal.fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  (Internal.queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

theorem Internal.queryBound_fourKeygenComp_3 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (Internal.fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₃ T₃ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  (Internal.queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

theorem Internal.queryBound_fourKeygenComp_4 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (Internal.fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₄ T₄ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            fixedRootQueries starkModel sys₃ T₃)) :=
  (Internal.queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

theorem Internal.run_fourKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds)
    (H : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
      PinnedSpongeAns fslots slots width) :
    (Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (fourCircuitStepMax B₁ B₂ B₃ B₄)
          (fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄)
          (fourCircuitRowMax sys₁ sys₂ sys₃ sys₄) H,
       sharedFixedRootH s₀ sys₂ T₂ (fourCircuitStepMax B₁ B₂ B₃ B₄)
          (fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄)
          (fourCircuitRowMax sys₁ sys₂ sys₃ sys₄) H,
       sharedFixedRootH s₀ sys₃ T₃ (fourCircuitStepMax B₁ B₂ B₃ B₄)
          (fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄)
          (fourCircuitRowMax sys₁ sys₂ sys₃ sys₄) H,
       sharedFixedRootH s₀ sys₄ T₄ (fourCircuitStepMax B₁ B₂ B₃ B₄)
          (fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄)
          (fourCircuitRowMax sys₁ sys₂ sys₃ sys₄) H) := by
  simp [Internal.fourKeygenComp, OracleComp.run_bind, OracleComp.run_pure, Internal.run_singleKeygenCompFull s₀]

private noncomputable def multiKeygenComp {fslots slots width stepMax chunkMax rowMax : ℕ} :
    ∀ {k : ℕ}, (Fin k → System Goldilocks Digest) → (Fin k → FixedTrace Goldilocks) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) (Fin k → Digest)
  | 0, _, _ => .pure Fin.elim0
  | _ + 1, sys, T =>
    (Internal.singleKeygenCompFull stepMax chunkMax rowMax (sys 0) (T 0)).bind fun d0 =>
      (multiKeygenComp (fun i => sys i.succ) (fun i => T i.succ)).bind fun ds =>
        .pure (Fin.cons d0 ds)

private theorem queryBound_multiKeygenComp {fslots slots width stepMax chunkMax rowMax : ℕ} :
    ∀ {k : ℕ} (sys : Fin k → System Goldilocks Digest) (T : Fin k → FixedTrace Goldilocks),
      (multiKeygenComp (fslots := fslots) (slots := slots) (width := width)
        (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax) sys T).QueryBound
        (∑ i : Fin k, fixedRootQueries starkModel (sys i) (T i))
  | 0, _, _ => by
    simp only [multiKeygenComp, Fin.sum_univ_zero]
    trivial
  | _ + 1, sys, T => by
    rw [Fin.sum_univ_succ]
    refine (Internal.queryBound_singleKeygenCompFull _ _ _ (sys 0) (T 0)).bind fun _ => ?_
    exact ((queryBound_multiKeygenComp (fun i => sys i.succ) (fun i => T i.succ)).bind
      fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem run_multiKeygenComp {fslots slots width stepMax chunkMax rowMax : ℕ}
    (s₀ : Digest) :
    ∀ {k : ℕ} (sys : Fin k → System Goldilocks Digest) (T : Fin k → FixedTrace Goldilocks)
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width),
      (multiKeygenComp (fslots := fslots) (slots := slots) (width := width)
        (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax) sys T).run H =
        fun i : Fin k => sharedFixedRootH s₀ (sys i) (T i) stepMax chunkMax rowMax H
  | 0, _, _, _ => by
    funext i
    exact Fin.elim0 i
  | _ + 1, sys, T, H => by
    simp only [multiKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
      Internal.run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

noncomputable def Internal.multiHopInnerKeygenComp {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    OracleComp (fun _ : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops =>
      PinnedSpongeAns fslots slots width) (Digest × (Fin k → Digest)) :=
  (Internal.singleKeygenCompFull (multiHopInnerStepMax B_in B_hops)
    (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
    (multiHopInnerRowMax sys_in sys_hops) sys_in T_in).bind fun d_in =>
    (multiKeygenComp (stepMax := multiHopInnerStepMax B_in B_hops)
      (chunkMax := multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
      (rowMax := multiHopInnerRowMax sys_in sys_hops) sys_hops T_hops).bind fun ds =>
      .pure (d_in, ds)

theorem Internal.queryBound_multiHopInnerKeygenComp_in {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (Internal.multiHopInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys_in T_in B_in sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys_in T_in +
          ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j)) :=
  (Internal.queryBound_singleKeygenCompFull _ _ _ sys_in T_in).bind fun _ =>
    ((queryBound_multiKeygenComp sys_hops T_hops).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

theorem Internal.queryBound_multiHopInnerKeygenComp_hop {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    (Internal.multiHopInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys_in T_in B_in sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel (sys_hops j) (T_hops j) +
          (fixedRootQueries starkModel sys_in T_in +
            ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sys_hops i) (T_hops i))) := by
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => fixedRootQueries starkModel (sys_hops i) (T_hops i)) (Finset.mem_univ j)
  exact (Internal.queryBound_multiHopInnerKeygenComp_in sys_in T_in B_in sys_hops T_hops B_hops).mono
    (by omega)

theorem Internal.run_multiHopInnerKeygenComp {fslots slots width k : ℕ}
    (s₀ : Digest)
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    (H : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
      PinnedSpongeAns fslots slots width) :
    (Internal.multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H =
      (sharedFixedRootH s₀ sys_in T_in (multiHopInnerStepMax B_in B_hops)
          (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
          (multiHopInnerRowMax sys_in sys_hops) H,
       fun j : Fin k => sharedFixedRootH s₀ (sys_hops j) (T_hops j)
          (multiHopInnerStepMax B_in B_hops)
          (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
          (multiHopInnerRowMax sys_in sys_hops) H) := by
  simp [Internal.multiHopInnerKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    Internal.run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]

noncomputable def Internal.multiHopTwoInnerKeygenComp {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    OracleComp (fun _ : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × (Fin k → Digest)) :=
  let sM := multiHopTwoInnerStepMax B₁ B₂ B_hops
  let cM := multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops
  let rM := multiHopTwoInnerRowMax sys₁ sys₂ sys_hops
  (Internal.singleKeygenCompFull sM cM rM sys₁ T₁).bind fun d₁ =>
    (Internal.singleKeygenCompFull sM cM rM sys₂ T₂).bind fun d₂ =>
      (multiKeygenComp (stepMax := sM) (chunkMax := cM) (rowMax := rM) sys_hops T_hops).bind
        fun ds => .pure (d₁, d₂, ds)

theorem Internal.queryBound_multiHopTwoInnerKeygenComp_1 {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (Internal.multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ +
            ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j))) :=
  (Internal.queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (Internal.queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      ((queryBound_multiKeygenComp sys_hops T_hops).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

theorem Internal.queryBound_multiHopTwoInnerKeygenComp_2 {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (Internal.multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ +
            ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j))) :=
  (Internal.queryBound_multiHopTwoInnerKeygenComp_1 sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).mono
    (by omega)

theorem Internal.queryBound_multiHopTwoInnerKeygenComp_hop {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    (Internal.multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel (sys_hops j) (T_hops j) +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sys_hops i) (T_hops i))) := by
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => fixedRootQueries starkModel (sys_hops i) (T_hops i)) (Finset.mem_univ j)
  exact (Internal.queryBound_multiHopTwoInnerKeygenComp_1 sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).mono
    (by omega)

theorem Internal.run_multiHopTwoInnerKeygenComp {fslots slots width k : ℕ}
    (s₀ : Digest)
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    (H : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
      PinnedSpongeAns fslots slots width) :
    (Internal.multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (multiHopTwoInnerStepMax B₁ B₂ B_hops)
          (multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops)
          (multiHopTwoInnerRowMax sys₁ sys₂ sys_hops) H,
       sharedFixedRootH s₀ sys₂ T₂ (multiHopTwoInnerStepMax B₁ B₂ B_hops)
          (multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops)
          (multiHopTwoInnerRowMax sys₁ sys₂ sys_hops) H,
       fun j : Fin k => sharedFixedRootH s₀ (sys_hops j) (T_hops j)
          (multiHopTwoInnerStepMax B₁ B₂ B_hops)
          (multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops)
          (multiHopTwoInnerRowMax sys₁ sys₂ sys_hops) H) := by
  simp [Internal.multiHopTwoInnerKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    Internal.run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]

theorem Internal.two_circuit_combine_full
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
        (runWithOracle H (advU ((Internal.twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((Internal.twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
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
          (runWithOracle H (advU ((Internal.twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_twoKeygenCompFull s₀])
  rw [hSumEq]
  exact avg_measProb_le_add_full hImp hBound₁ hBound₂

theorem Internal.three_circuit_combine_full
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
        (runWithOracle H (advU ((Internal.threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((Internal.threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBound₃ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₃ H)
        (runWithOracle H (advU ((Internal.threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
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
          (runWithOracle H (advU ((Internal.threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_threeKeygenCompFull s₀])
  rw [hSumEq]
  exact avg_measProb_le_add3_full hImp hBound₁ hBound₂ hBound₃

theorem Internal.four_circuit_combine_qrom
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds)
    {advU : Digest × Digest × Digest × Digest → ℕ →
      QState (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad P₁ P₂ P₃ P₄ : (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
      PinnedSpongeAns fslots slots width) →
      FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (P₁ H)] [∀ H, DecidablePred (P₂ H)]
    [∀ H, DecidablePred (P₃ H)] [∀ H, DecidablePred (P₄ H)]
    {b₁ b₂ b₃ b₄ : ℝ}
    (hBound₁ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₁ H)
        (runWithOracle H (advU ((Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBound₃ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₃ H)
        (runWithOracle H (advU ((Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₃)
    (hBound₄ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₄ H)
        (runWithOracle H (advU ((Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₄)
    (hImp : ∀ H a, PBad H a → P₁ H a ∨ P₂ H a ∨ P₃ H a ∨ P₄ H a) :
    let stepMax := fourCircuitStepMax B₁ B₂ B₃ B₄
    let chunkMax := fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄
    let rowMax := fourCircuitRowMax sys₁ sys₂ sys₃ sys₄
    (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₄ T₄ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ b₁ + b₂ + b₃ + b₄ := by
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
            PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₄ T₄ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H
            (advU ((Internal.fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_fourKeygenComp s₀])
  rw [hSumEq]
  exact avg_measProb_le_add4_full hImp hBound₁ hBound₂ hBound₃ hBound₄

theorem Internal.multiHopInner_combine_qrom
    {fslots slots width k : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest)
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad P_in : (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
      PinnedSpongeAns fslots slots width) →
      MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    {P_hop : Fin k → (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
      PinnedSpongeAns fslots slots width) →
      MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (P_in H)]
    [∀ j H, DecidablePred (P_hop j H)]
    {b_in : ℝ} {b_hop : Fin k → ℝ}
    (hBoundIn : (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P_in H)
        (runWithOracle H
          (advU ((Internal.multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b_in)
    (hBoundHop : ∀ j : Fin k, (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P_hop j H)
        (runWithOracle H
          (advU ((Internal.multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b_hop j)
    (hImp : ∀ H a, PBad H a → P_in H a ∨ ∃ j : Fin k, P_hop j H a) :
    let stepMax := multiHopInnerStepMax B_in B_hops
    let chunkMax := multiHopInnerChunkMax sys_in B_in sys_hops B_hops
    let rowMax := multiHopInnerRowMax sys_in sys_hops
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
          PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sys_in T_in stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sys_hops j) (T_hops j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ b_in + ∑ j : Fin k, b_hop j := by
  classical
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
            PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sys_in T_in stepMax chunkMax rowMax H,
                     fun j => sharedFixedRootH s₀ (sys_hops j) (T_hops j)
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H
            (advU ((Internal.multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_multiHopInnerKeygenComp s₀])
  rw [hSumEq]
  have hHops := avg_measProb_le_sum_fin
    (PBad := fun H a => ∃ j : Fin k, P_hop j H a) (fun _ _ h => h) hBoundHop
  exact avg_measProb_le_add_full hImp hBoundIn hHops

theorem Internal.multiHopTwoInner_combine_qrom
    {fslots slots width k : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest)
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    {advU : Digest × Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad P₁ P₂ : (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
      PinnedSpongeAns fslots slots width) →
      MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    {P_hop : Fin k → (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
      PinnedSpongeAns fslots slots width) →
      MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (P₁ H)] [∀ H, DecidablePred (P₂ H)]
    [∀ j H, DecidablePred (P_hop j H)]
    {b₁ b₂ : ℝ} {b_hop : Fin k → ℝ}
    (hBound₁ : (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₁ H)
        (runWithOracle H
          (advU ((Internal.multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H
          (advU ((Internal.multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBoundHop : ∀ j : Fin k, (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P_hop j H)
        (runWithOracle H
          (advU ((Internal.multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b_hop j)
    (hImp : ∀ H a, PBad H a → P₁ H a ∨ P₂ H a ∨ ∃ j : Fin k, P_hop j H a) :
    let stepMax := multiHopTwoInnerStepMax B₁ B₂ B_hops
    let chunkMax := multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops
    let rowMax := multiHopTwoInnerRowMax sys₁ sys₂ sys_hops
    (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sys_hops j) (T_hops j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ b₁ + b₂ + ∑ j : Fin k, b_hop j := by
  classical
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
            PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
                     fun j => sharedFixedRootH s₀ (sys_hops j) (T_hops j)
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H
            (advU ((Internal.multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_multiHopTwoInnerKeygenComp s₀])
  rw [hSumEq]
  have hHops := avg_measProb_le_sum_fin
    (PBad := fun H a => ∃ j : Fin k, P_hop j H a) (fun _ _ h => h) hBoundHop
  exact avg_measProb_le_add3_full hImp hBound₁ hBound₂ hHops

/-! ### 1D. Public Zero-Factor-of-`m`-Loss `m`-Attempt Same-Circuit Standard-QRO Engines -/

section SharedManyQrom

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3.KeyChecked Cryptix.CertiFRI.Audit05Qrom64

private theorem inSpongeQueryBound_mono_full {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ}
    (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂) {q : _} :
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₁ c₁ r₁ q →
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₂ c₂ r₂ q := by
  cases q with
  | chal i prev m =>
    intro ⟨hi, hlen⟩
    exact ⟨Nat.lt_of_lt_of_le hi hs, hlen.trans hc⟩
  | other hq =>
    cases hq with
    | rows xs => intro hsz; exact hsz.trans hr
    | node _ _ => intro _; trivial

private theorem compInDomain_concreteEncQuery_mono_full {fslots slots width : ℕ}
    {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ} (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂)
    {α : Type*}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) α}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q} :
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₁ c₁ r₁) c f →
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₂ c₂ r₂) c f := by
  induction c with
  | pure _ => intro _; trivial
  | queryBind q k ih =>
    intro ⟨hq, hk⟩
    refine ⟨?_, ih (f q) hk⟩
    unfold concreteEncQuery at hq ⊢
    split_ifs at hq with h1
    · have h2 := inSpongeQueryBound_mono_full hs hc hr h1
      simp [h2]
    · simp at hq

private noncomputable def batchCompListFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool) :
    List (PAttemptPruned Goldilocks GoldilocksExt3 Digest) →
    OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Unit
  | [] => .pure ()
  | pa :: rest =>
    (batchComp s₀ starkModel sys B multiArity pa).bind fun _ =>
      batchCompListFull s₀ sys B multiArity rest

private theorem queryBound_batchCompListFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool)
    {Nv : ℕ} (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)) :
    (batchCompListFull (fslots := fslots) (slots := slots) (width := width)
      s₀ sys B multiArity pas).QueryBound (pas.length * Nv) := by
  induction pas with
  | nil => simp [batchCompListFull]
  | cons pa rest ih =>
    have hpa : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel sys B multiArity pa).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel sys B multiArity pa).mono hNv
    exact (hpa.bind fun _ => ih).mono (by simp [Nat.succ_mul]; omega)

private theorem compInDomain_batchCompListFull {fslots slots width stepMax chunkMax rowMax : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool)
    (hstepMax : pinnedSpongeMaxSteps B 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity) (hfixed : sys.FixedOk)
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)}
    (hpas : ∀ pa ∈ pas,
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity f pa = true ∧
      BatchCoveredPinned sys B pa) :
    CompInDomain
      (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
      (batchCompListFull s₀ sys B multiArity pas) f := by
  induction pas with
  | nil => trivial
  | cons pa rest ih =>
    rw [batchCompListFull, compInDomain_bind]
    have hhd := hpas pa List.mem_cons_self
    refine ⟨compInDomain_concreteEncQuery_mono_full hstepMax hchunkMax hrowMax
        (compInDomain_batchComp_of_accepts s₀ starkModel sys B multiArity hcap hfixed f pa
          hhd.1 hhd.2),
      ih fun pa' hmem => hpas pa' (List.mem_cons_of_mem pa hmem)⟩

private theorem outcome_batchCompListFull_mem {fslots slots width : ℕ}
    {s₀ : Digest} {sys : System Goldilocks Digest} {B : Bounds} {multiArity : Bool}
    {pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)}
    {l₀ l_end : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {out : Unit}
    (hout : Outcome (batchCompListFull s₀ sys B multiArity pas) l₀ out l_end)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest} (hmem : pa ∈ pas) :
    ∃ l_a l_b b, l_b <+: l_end ∧
      Outcome (batchComp s₀ starkModel sys B multiArity pa) l_a b l_b := by
  induction pas generalizing l₀ with
  | nil => cases hmem
  | cons hd tl ih =>
    obtain ⟨b, l_mid, hhd, htl⟩ := outcome_bind.mp hout
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨l₀, l_mid, b, htl.prefix, hhd⟩
    · exact ih htl hmem'

/-- **Public `m`-Attempt Dominating-Domain & Multi-Keygen Standard-QRO Master Theorem** yielding
`BatchStatementHoldsFieldBase` for ALL `m` accepted proofs on a single circuit `(sys, T, B)` with
**ZERO `balanceKeyOk`**, **ZERO `statementOk`**, and **ZERO factor-of-`m` union-bound loss**
(executes ONE compressed-oracle bad-DB reduction against `rootCompSponge >> batchCompList` of
query cost `m * Nv + NT`). -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Cryptix.CertiFRI.Stark.Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([Cryptix.CertiFRI.Stark.observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv m : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          P_att pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            P_att pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := pinnedSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Unit :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        batchCompListFull s₀ (sys.withFixedCommit (projD dout)) B.toBounds multiArity (attempts dout a)
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Unit :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (m * Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchCompListFull (fslots := fslots) (slots := slots) (width := width)
        s₀ (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempts dout a)).QueryBound (m * Nv) :=
      hlen dout a ▸ queryBound_batchCompListFull s₀ (sys.withFixedCommit (projD dout)) B.toBounds
        multiArity hNv (attempts dout a)
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]
      norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩
      exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepOwn
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]
    norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (m * Nv + NT))) ≤
        32 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (m * Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (m * Nv + NT) = Q + m * Nv + NT + NT_all := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (m * Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (m * Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      ((∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds pa ∧
          P_att pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) →
      (∀ k : Fin (m * Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (m * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (m * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨hAll, pa, hpaMem, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < m * Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _, ?_⟩
      exact compInDomain_batchCompListFull s₀ sys' B.toBounds multiArity
        hstepMax hchunkMax hrowMax hcap hfixed
        (fun pa' hmem => ⟨(hAll pa' hmem).1, (hAll pa' hmem).2.1⟩)
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepOwn D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hlist_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hlist_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      change r_out = projD dout
      rw [hd_eq, hkg_proj H, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]
        exact hlD q v (dlookup_of_prefix hqv hlist_ver.prefix))
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepOwn l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    obtain ⟨haccH, hcov, hPatt⟩ := hAll pa hpaMem
    obtain ⟨l_a, l_b, b_pa, hlb_pref, hbatch_ver⟩ := outcome_batchCompListFull_mem hlist_ver hpaMem
    have hlb_H : ∀ q v, l_b.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hlb_pref)
    have hlb_fD : ∀ q v, l_b.dlookup q = some v → f_D q = v :=
      fun q v hqv => hlfD q v (dlookup_of_prefix hqv hlb_pref)
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlb_H hlb_fD hcov haccH
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa) l' b_pa l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by
        rw [hlu q]
        exact hlD q v (dlookup_of_prefix hqv hlb_pref))
    have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
    have hpre : PreOk sys B.toBounds pa.batch.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
      multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
      hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
      (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
    refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
    have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
      (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
    refine ⟨w, ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
      ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
      senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
        (fun q hq => (hpairs q hq).2), hbal⟩,
      fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
    · exact Polynomial.natDegree_le_iff_degree_le.mpr
        (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
    · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
      exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (m * Nv + NT)
    (fun dout a H =>
      (∀ pa ∈ attempts dout a,
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
        BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds pa ∧
        P_att pa) ∧
      ∃ pa ∈ attempts dout a,
        ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
    BadDB hImp hBad

/-- **Full-Cap `61.5`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness** for any inner
`v6` key passing `Pinned.keyOk`, yielding `BatchStatementHoldsFieldBase` for ALL `m` attempts at
the exact single-circuit `(7/8)` coefficient (ZERO factor-of-`m` union-bound loss!). -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hkey : Pinned.keyOk key = true) (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps (Pinned.aiurProfile key).bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys (Pinned.aiurProfile key).bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (m : ℕ)
    (hQ : (Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : (Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Pinned.aiurProfile key).bounds.toBounds pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T
              (Pinned.aiurProfile key).bounds pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d)
              (Pinned.aiurProfile key).bounds.toBounds pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T
                (Pinned.aiurProfile key).bounds pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  set B := (Pinned.aiurProfile key).bounds
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Cryptix.CertiFRI.Stark.Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs false starkModel (sys.withFixedCommit d) (569 / 1024)
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    s₀ sys T (569 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFam starkModel sys (569 / 1024) B.toBounds _ Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys (569 / 1024) B.toBounds _ Pd)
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
    hfixed hheightOk (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen' hd m_msg =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := 5) (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (569 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _
          rw [hbl]
          norm_num)
        (show ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) <
              (5 : ℕ) + 1 by
          change ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (5 : ℕ) + 1
          rw [hbl]
          norm_num)
        hfslots
        (pinPcsStep_bin (by positivity) hfslots hslots hwidth (hcpow.trans hwidth)
          (show (sys.withFixedCommit d).fri.queryPowBits ≤ width by
            change sys.fri.queryPowBits ≤ width
            omega)
          (fun v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs))
        hlen' m_msg hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hQ' : ((Q + NT_aux) + (m * Nv) + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + (m * Nv) + 2 * NT = Q + m * Nv + 2 * NT + NT_aux := by omega
    rw [this]
    exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine ((le_of_eq ?_).trans hmain).trans ?_
  · congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun a => by simp [B]) rfl
  rw [hnat]
  calc 32 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
          ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + ((m * Nv : ℕ) : ℝ) + 2 * (NT : ℝ)) ^ 2) /
          (2 : ℝ) ^ 123) := harith
    _ = (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
          push_cast
          ring

/-- **Tightened `64.0`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness** for
`IxVm2p23_4096ShShape` (`BatchLogDegLE 23`, ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO
factor-of-`m` union-bound loss!). -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          BatchLogDegLE 23 pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            BatchLogDegLE 23 pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hshape.hadm
  have hmainW := Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound hshape.hmainOk
  have hN : BoundsLE sys B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) :=
    ⟨by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hshape.hlogBlowup]
    norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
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
      B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) (553 / 1024)
      hshape.hlogBlowup hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hshape.hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr fun h => absurd hdeg h)
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hshape.hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hshape.hlogBlowup]; norm_num) (by positivity)
    (fun d msgs chals hlen' hd m_msg =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _
          rw [hshape.hlogBlowup]
          norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hshape.hlogBlowup
          hshape.hnumQueries hshape.hqueryPow hfslots hslots hwidth hcommit hquery)
        hlen' m_msg hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hQ' : (Q + NT_aux) + (m * Nv) + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast
  ring

/-- **Full-Cap `61.5`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness for EP1
`compact400KBBalanced` (`multiArity = true`)** yielding `BatchStatementHoldsFieldBase` for ALL
`m` attempts at the exact single-circuit `(7/8)` coefficient (ZERO `balanceKeyOk`, ZERO
`statementOk`, ZERO factor-of-`m` union-bound loss!). -/
theorem ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared_many
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : (Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Cryptix.CertiFRI.Stark.Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs true starkModel (sys.withFixedCommit d) (77 / 256)
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    s₀ sys T (77 / 256) B true hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj (fun _ => hcap)
    (sdoomedPinnedFam starkModel sys (77 / 256) B.toBounds _ Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys (77 / 256) B.toBounds _ Pd)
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
    hfixed hheightOk (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (by positivity)
    (fun d msgs chals hlen' hd m_msg =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := 8) (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (77 / 256) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _
          rw [hlb]
          norm_num)
        (show ((77 / 256 : ℝ) - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            ((77 / 256 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) <
              (8 : ℕ) + 1 by
          change ((77 / 256 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            ((77 / 256 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (8 : ℕ) + 1
          rw [hlb]
          norm_num)
        hfslots
        (pinPcsStep_multi (sys := sys.withFixedCommit d) hcap (by positivity) hfslots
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
          (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced
            (sys.withFixedCommit d) hfri hcap v hs))
        hlen' m_msg hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 8 hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hEqProb :
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            (∀ pa ∈ attempts dout a,
              batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
                (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
              BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) ∧
            ∃ pa ∈ attempts dout a,
              ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            (∀ pa ∈ attempts dout a,
              batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
                (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
              BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
              True) ∧
            ∃ pa ∈ attempts dout a,
              ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun a => by simp) rfl
  have hQ' : ((Q + NT_aux) + (m * Nv) + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + (m * Nv) + 2 * NT = Q + m * Nv + 2 * NT + NT_aux := by omega
    rw [this]
    exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine (le_of_eq hEqProb).trans (hmain.trans ?_)
  rw [hnat]
  calc 32 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
          ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + ((m * Nv : ℕ) : ℝ) + 2 * (NT : ℝ)) ^ 2) /
          (2 : ℝ) ^ 123) := harith
    _ = (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
          push_cast
          ring

/-- **Tightened `64.0`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness for EP1
`compact400KBBalanced` (`multiArity = true`, `BatchLogDegLE 23`, ZERO static `hk` via `Kmax = 32`)**
yielding `BatchStatementHoldsFieldBase` for ALL `m` attempts at the exact single-circuit `(7/8)`
coefficient (ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO factor-of-`m` union-bound loss!). -/
theorem ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          BatchLogDegLE 23 pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            BatchLogDegLE 23 pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hmainW := Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound hmainOk
  have hN : BoundsLE sys B.toBounds (Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B) :=
    ⟨by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL13 : ((289 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((289 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (13 : ℕ) + 1 := by
    rw [hlb]
    norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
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
      exact ite_eq_left_iff.mpr fun h => absurd hdeg h)
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (by positivity)
    (fun d msgs chals hlen' hd m_msg =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsMultiH (sys.withFixedCommit d) (23 + sys.fri.logBlowup) 32 (289 / 1024))
        (L := 13) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (289 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _
          rw [hlb]
          norm_num) hL13 hfslots
        (by
          show PinPcsStep
            (pinPcsMultiH (sys.withFixedCommit d) (23 + sys.fri.logBlowup) 32 (289 / 1024)) _
          rw [hlb]
          exact pinPcsStep_multiH_ep1Balanced_289_133_k (sys.withFixedCommit d) hfri
            (by decide) hfslots hslots hwidth)
        hlen' m_msg hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 13 hC hZ hβ hγ
          (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hQ' : (Q + NT_aux) + (m * Nv) + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast
  ring

/-- **Tightened `64.0`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness for shipped
Option C `Ep1V6Tiling2SingleShape`** (`multiArity = true`, `BatchLogDegLE 23`, ZERO static `hk`
via `Kmax = 32`, ZERO factor-of-`m` union-bound loss!). -/
theorem ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared_many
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          BatchLogDegLE 23 pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            BatchLogDegLE 23 pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1Tiling2Single_hypotheses hshape
  exact ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many s₀ sys T B hshape.hfri hshape.hadm
    hshape.hmainOk hT hpreH hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0 m hQ hNv
    attempts hlen

/-- **Tightened `64.0`-Bit Zero-Loss `m`-Attempt Same-Circuit Shared-QRO Soundness for shipped
Option B `Ep1V6Tiling2MixedShape`** (`multiArity = true`, `BatchLogDegLE 23`, ZERO static `hk`
via `Kmax = 32`, ZERO factor-of-`m` union-bound loss!). -/
theorem ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared_many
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          BatchLogDegLE 23 pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) true
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            BatchLogDegLE 23 pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1Tiling2Mixed_hypotheses hshape
  exact ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many s₀ sys T B hshape.hfri hshape.hadm
    hshape.hmainOk hT hpreH hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0 m hQ hNv
    attempts hlen

end SharedManyQrom

end MultiCircuitDomains

/-! ## Section 2: Zero-Loss `ShardedTopo` Multi-Shard Standard-QRO (`PartitionGlue` +
    `TopoShardOrdered`) -/

section ShardedTopoDeterministic

private theorem extractShardLeafInputs_of_conclusions
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {b : _root_.Address} :
    ∀ {m : ℕ} (shardSpecs : Fin m → ByteArray × Ix.Claim) (dS : Fin m → Digest16),
      (∀ j : Fin m,
        Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
        IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
        IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure (shardSpecs j).1) =
          addr64OfDigest16 (dS j)) →
      (∀ j : Fin m,
        @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) (dS j)) →
      ∃ shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput,
        shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs ∧
        (∀ s ∈ shards,
          ParamsByteListOk s.params ∧
          Ix.Claim.de s.claimBytes = .ok s.claim ∧
          IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b s.claim ∧
          IxCCAiur.IxVM.b2m16PureAddr64 s.params.claim =
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure s.claimBytes) ∧
          (ClaimBytesCollision s.params s.claimBytes ∨
            (let dS' := IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure s.claimBytes)
             IxCCAiur.IxVM.verify s.params dS'.lo.w0 dS'.lo.w1 dS'.lo.w2 dS'.lo.w3 dS'.lo.w4 dS'.lo.w5 dS'.lo.w6 dS'.lo.w7 dS'.hi.w0 dS'.hi.w1 dS'.hi.w2 dS'.hi.w3 dS'.hi.w4 dS'.hi.w5 dS'.hi.w6 dS'.hi.w7 =
               1)))
  | 0, _, _, _, _ => ⟨[], by simp, fun _ hm => nomatch hm⟩
  | _ + 1, shardSpecs, dS, hOk, hConc => by
    obtain ⟨hDe0, hScope0, hDig0⟩ := hOk 0
    obtain ⟨p0, hpOk0, hv0, hHash0, _, _, _, _, _⟩ := hConc 0
    obtain ⟨shRest, hMapRest, hAllRest⟩ :=
      extractShardLeafInputs_of_conclusions hΩ (fun j => shardSpecs j.succ) (fun j => dS j.succ)
        (fun j => hOk j.succ) (fun j => hConc j.succ)
    let sHd : IxCCAiur.IxVM.PartitionGlue.ShardLeafInput := ⟨p0, (shardSpecs 0).1, (shardSpecs 0).2⟩
    refine ⟨sHd :: shRest, ?_, fun s hs => ?_⟩
    · simp only [List.map_cons, List.ofFn_succ, sHd, hMapRest]
    · rcases List.mem_cons.mp hs with rfl | hmem
      · refine ⟨hpOk0, hDe0, hScope0, hHash0.trans hDig0.symm, ?_⟩
        by_cases hEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList p0.claim = (shardSpecs 0).1
        · refine Or.inr ?_
          dsimp only
          rw [hDig0]
          exact hv0
        · refine Or.inl ⟨hEq, ?_⟩
          exact IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq
            (_root_.Address.b2m16Pure_size _) (hHash0.trans hDig0.symm)
      · exact hAllRest s hmem

/-- **Pure Deterministic `ShardedTopo` Gluing Lift (ZERO classical `ByteAns` oracle!):**
Given `IxVMCompiledConclusion VSet.{u}` for ONE binding leaf (`dB`) and `m` shard leaves (`dS j`)
with `TopoShardOrdered VSet.{u}` on matching verified partitions, directly discharges
`ShardedPartitionGluedOutcome` (`Ix.Kernel.Consistent X_final`, no `Empty`,
`EnvModelT VSet.{u} .verified X_final`, `Nonempty (Model W X_final)`, `PartitionScheduleFrom`,
`SeedSingletonByteTied`, and `gluePartition_no_False_seed` for every shard!). -/
theorem shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bindRef : ByteArray} {b : _root_.Address}
    (hBindDe : Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b))
    {dB : Digest16}
    (hDigB : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
      addr64OfDigest16 dB)
    (hConcB : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB)
    {m : ℕ} {shardSpecs : Fin m → ByteArray × Ix.Claim} {dS : Fin m → Digest16}
    (hShardOk : ∀ j : Fin m,
      Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
      IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure (shardSpecs j).1) =
        addr64OfDigest16 (dS j))
    (hConcS : ∀ j : Fin m,
      @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) (dS j))
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) :
    ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨pBind, hOkB, hvB, hHashB, _, _, _, _, _⟩ := hConcB
  obtain ⟨shards, hMapEq, hShardsInfo⟩ :=
    extractShardLeafInputs_of_conclusions hΩ shardSpecs dS hShardOk hConcS
  refine ⟨pBind, shards, hMapEq, hOkB, hHashB.trans hDigB.symm,
    fun s hs => let ⟨hok, _, _, hhash, _⟩ := hShardsInfo s hs; ⟨hok, hhash⟩, ?_⟩
  by_cases hBindEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList pBind.claim = bindRef
  · have hVerB :
        let dw := IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef)
        IxCCAiur.IxVM.verify pBind dw.lo.w0 dw.lo.w1 dw.lo.w2 dw.lo.w3 dw.lo.w4 dw.lo.w5 dw.lo.w6 dw.lo.w7 dw.hi.w0 dw.hi.w1 dw.hi.w2 dw.hi.w3 dw.hi.w4 dw.hi.w5 dw.hi.w6 dw.hi.w7 = 1 := by
      dsimp only
      rw [hDigB]
      exact hvB
    by_cases hAllVer : ∀ s ∈ shards,
        let dS' := IxCCAiur.IxVM.WireLift.addr64OfAddress
          (_root_.Address.blake3Pure s.claimBytes)
        IxCCAiur.IxVM.verify s.params dS'.lo.w0 dS'.lo.w1 dS'.lo.w2 dS'.lo.w3 dS'.lo.w4 dS'.lo.w5 dS'.lo.w6 dS'.lo.w7 dS'.hi.w0 dS'.hi.w1 dS'.hi.w2 dS'.hi.w3 dS'.hi.w4 dS'.hi.w5 dS'.hi.w6 dS'.hi.w7 = 1
    · have hVP : IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards :=
        { bindOk := hOkB
          bindDe := hBindDe
          bindVer := hVerB
          shardsValid := fun s hs =>
            let ⟨hok, hde, hsc, _, _⟩ := hShardsInfo s hs
            ⟨hok, hde, hsc, hAllVer s hs⟩ }
      have hCohB := IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
        Ix.Kernel.VSet.{u} (hTopo pBind shards hMapEq hVP)
      rcases @IxCCAiur.IxVM.PartitionGlue.gluePartition_actually_hashed_byte_tied.{u + 1, u}
          Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind bindRef b shards
          hVP hCohB with
        hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
          hBindW, hRoleBytes, hPeB, hPrimX, hExtB, hMFin, hUniv, hCons, hNoEmpty,
          hSched, hLeafExt, hBindSeeds, hShardsOut⟩
      · exact Or.inr (Or.inr (Or.inl hCol))
      · have hModVSet : Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X_final) := by
          obtain ⟨⟨mp, _⟩, _⟩ := hMFin
          exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩
        refine Or.inr (Or.inr (Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final,
          leafSts, leafSeeds, leafRess, hBindW, hRoleBytes, hPeB, hPrimX, hExtB, hMFin,
          hModVSet, hUniv, hCons, hNoEmpty,
          IxCCAiur.IxVM.PartitionGlue.partitionScheduleFrom_const_origin hSched,
          hSched, hLeafExt, hBindSeeds, fun j => ⟨(hShardsOut j).1, fun a ha =>
            ⟨((hShardsOut j).2 a ha).1, ((hShardsOut j).2 a ha).2,
              fun _ _ _ hlk _ _ _ hSing _ _ hw =>
                IxCCAiur.IxVM.PartitionGlue.seedSingletonByteTied_no_False hCons
                  ((hShardsOut j).2 a ha).2 hlk hSing hw⟩⟩⟩))
    · have hColEx : ∃ s ∈ shards, ClaimBytesCollision s.params s.claimBytes := by
        obtain ⟨s, hns⟩ := Classical.not_forall.mp hAllVer
        have hs : s ∈ shards := Classical.byContradiction fun h => hns fun hm => absurd hm h
        have hnot : ¬ (let dS' := IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure s.claimBytes);
            IxCCAiur.IxVM.verify s.params dS'.lo.w0 dS'.lo.w1 dS'.lo.w2 dS'.lo.w3 dS'.lo.w4 dS'.lo.w5 dS'.lo.w6 dS'.lo.w7 dS'.hi.w0 dS'.hi.w1 dS'.hi.w2 dS'.hi.w3 dS'.hi.w4 dS'.hi.w5 dS'.hi.w6 dS'.hi.w7 = 1) :=
          fun hp => hns fun _ => hp
        rcases (hShardsInfo s hs).2.2.2.2 with hCol | hOk
        · exact ⟨s, hs, hCol⟩
        · exact absurd hOk hnot
      exact Or.inr (Or.inl hColEx)
  · refine Or.inl ⟨hBindEq, ?_⟩
    exact IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq
      (_root_.Address.b2m16Pure_size _) (hHashB.trans hDigB.symm)

end ShardedTopoDeterministic

/-! ### Private Setup Packaging (reusing `CompiledDriverBridge` & `Frontend.CompiledEndToEnd`) -/

section PrivateSetupsFull

private theorem strictOk_parts_fullQrom {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true :=
  strictOk_parts_opt_cdb hStrict

private theorem compiledIxVMKeyPin_facts_fullQrom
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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

private theorem programLink_of_cert_exact_fullQrom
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

theorem Internal.verifiedIxVMProgram_cast_fullQrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem verifiedFrontendProgram_cast_fullQrom {rowCap : Nat}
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

theorem Internal.constraintsPlainOk_of_keyedPlainOk_fullQrom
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

theorem Internal.lookupRows_lt_of_aiurProfile_fullQrom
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

theorem Internal.lookupRows_lt_of_ixVm2p23_fullQrom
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

theorem Internal.lookupRows_lt_of_aggr2p22_fullQrom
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

structure Internal.DriverIxVMSetupFull
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (cert : CompiledCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key)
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

theorem Internal.exists_driverIxVMSetupFull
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
    Nonempty (Internal.DriverIxVMSetupFull rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
  have hGate := (strictOk_parts_fullQrom hStrict).1
  have hPtrEq := (strictOk_parts_fullQrom hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_fullQrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_fullQrom hb hex hk hsys (rootFactsFields16_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
      (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq) hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    Internal.verifiedIxVMProgram_cast_fullQrom hLcert hProgC
  have hplainC := Internal.constraintsPlainOk_of_keyedPlainOk_fullQrom hsys hcommit hplain hfixed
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

structure Internal.FrontendSetupFull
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
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF)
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

theorem Internal.exists_frontendSetupFull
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
    Nonempty (Internal.FrontendSetupFull rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF) := by
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hfactsF := compiledIxVMKeyPin_facts_fullQrom hsysF hdecF hfixedF hpinF
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_fullQrom hbF hexF hkF hsysF (rootFactsFields16_of_checks hrootF')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields16_of_checks_result hrootF')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgram_cast_fullQrom hLcertF hProgF0
  have hplainCF := Internal.constraintsPlainOk_of_keyedPlainOk_fullQrom hsysF hcommitF hplainF hfixedF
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

end PrivateSetupsFull

/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared_many

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered

end Refine.EndToEnd.CompiledIxVMFullQrom
