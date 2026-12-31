import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.IxVM.PartitionGlue

/-!
# Full-Stack Post-Quantum Standard-QRO E2E Soundness: 4-Circuit (`Frontend + IxVM + Aggr + EP1`),
Zero-Loss `ShardedTopo`, Explicit `no-False`, & Explicit-Chain `k`-Hop (`4`-Hop / `8`-Hop)
(`Refine.EndToEnd.CompiledIxVMFullQrom`)

Extends `Refine.EndToEnd.CompiledIxVMQrom` and `Refine.EndToEnd.CompiledIxVMOuterQrom` to full-stack standard-QRO
completeness over ONE shared finite ideal-sponge + Merkle quantum random
oracle `H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width`
with joint pre-adversary honest classical keygen (`permOracleV pinnedOpY`), **ZERO `balanceKeyOk`**,
**ZERO `statementOk`**, **ZERO `OuterTiling2*MirrorBridge`**, and **ZERO `ChildKnowledgeAfter`
quantum-rewinding overclaiming**:

## Architecture & Honest Cryptographic Boundary

1. **Section 1 — Arbitrary-Arity Dominating-Domain QRO Infrastructure & Public Zero-Loss
   `m`-Attempt Same-Circuit Engines (`*_shared_many`):**
   - `FourCircuitSpongeQuery` (`fourCircuitStepMax/ChunkMax/RowMax`, `fourKeygenComp`,
     `four_circuit_combine_qrom`) for simultaneous 4-circuit shared-QRO composition.
   - `MultiCircuitSpongeQuery`, `MultiHopWithInnerSpongeQuery`, and
     `MultiHopWithTwoInnerSpongeQuery` (`multiKeygenComp`, `multiHopInnerKeygenComp`,
     `multiHopTwoInnerKeygenComp`) for arbitrary `k`-hop explicit-chain shared-QRO composition.
   - Public `stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux` and zero-factor-of-`m`-loss
     same-circuit multi-attempt engines:
     * `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many` (`61.5b` full-cap, arbitrary `m`),
     * `ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many` (`64.0b` `IxVm2p23_4096ShShape`,
       `BatchLogDegLE 23`, arbitrary `m`),
     * `ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared_many` (`61.5b` multi-arity EP1, arbitrary `m`),
     * `ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many`,
       `ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared_many`, and
       `ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared_many` (`64.0b` honest shipped
       `Ep1V6Tiling2{Single,Mixed}Shape`, `BatchLogDegLE 23`, ZERO static `hk` via `Kmax = 32`,
       arbitrary `m`).

2. **Section 2 — Zero-Loss `ShardedTopo` Multi-Shard Standard-QRO (`PartitionGlue` +
   `TopoShardOrdered`):**
   - Pure deterministic bridge `shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered`
     (ZERO classical `ByteAns` oracle!) lifting `1` binding leaf + `m` shard leaf
     `IxVMCompiledConclusion VSet.{u}` witnesses directly to `ShardedPartitionGluedOutcome`
     (`Ix.Kernel.Consistent X_final`, no `Empty`, `EnvModelT VSet.{u} .verified X_final`,
     `Nonempty (Model W X_final)`, `PartitionScheduleFrom`, `SeedSingletonByteTied`, and
     `gluePartition_no_False_seed`).
   - 6 zero-factor-of-`(m + 1)`-loss `ShardedTopo` standard-QRO headlines via `*_shared_many`:
     single-circuit `kV` (`61.5b` & `64.0b`), 2-key `kA + kV` (`~61.0b` & `~63.5b`), and 3-key
     `kA + kV + Constructive EP1 LeanTiling2V1` (`~61.5b` & `~64.0b`).

3. **Section 3 — 4-Circuit Full-Stack Single-Shared-QRO (`Frontend + IxVM + Compiled Aggregator +
   Constructive EP1 LeanTiling2V1`):**
   - 8 full-stack 4-circuit headlines over ONE shared `FourCircuitSpongeQuery` covering ALL FOUR
     root shapes (`Catalog`, `DynamicLink`, `LinkedCheckEnv`, and zero-loss `(m + 1)`-leaf
     `ShardedTopo`) at both full-cap (`~61.5b`-per-term) and concrete (`~64.0b`-per-term:
     `IxVm2p23` Frontend + `IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`).

4. **Section 4 — Explicit `no-False` Corollaries (`IxVMNoFalse*Collision`) Across All
   Multi-Circuit QRO Families:**
   - 11 crisp `no-False` headlines covering `IxVM + EP1` (single-run `Check`/`CheckEnv` &
     two-run `Binding + {Check,CheckEnv}`), `Aggr + IxVM` (`Catalog`/`DynamicLink`/`LinkedCheckEnv`),
     `IxVM + Aggr + EP1`, and 4-circuit `Frontend + IxVM + Aggr + EP1`.

5. **Section 5 — Explicit-Chain `k`-Hop (`compactFourHops = 4` & `maxAiurHops = 8`)
   Single-Shared-QRO Headlines (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`):**
   - 10 multi-hop QRO headlines (`IxVM + k/4/8-hop EP1` at `61.5b` & `64.0b`, plus
     `Aggr + IxVM + k/8-hop EP1` at `64.0b` across `Catalog`/`DynamicLink`/`LinkedCheckEnv`)
     discharging `ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds` with exact uninflated
     `(k + 1)`-term / `(k + 2)`-term sums.
   - **Honest QRO Scope Boundary:** Every hop proof `attemptO ds a j` (`j : Fin k`) is explicitly
     output by the quantum adversary and verified against ONE shared standard QRO `H` (honest
     explicit-witness boundary; NO quantum rewinding or hidden-inner `ChildKnowledgeAfter`).

6. **Section 5B — Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Full-Stack, `ShardedTopo`,
   Explicit `no-False`, & Explicit-Chain Multi-Hop Capstones (`_withCap_fused_stream_fromExport_perChip`):**
   - Public `DriverIxVMSetupPerChipFull` / `exists_driverIxVMSetupPerChipFull` (reused downstream
     by `CompiledIxVMShippedOuterQrom`).
   - 10 concrete `64.0b`/`63.5b` (`IxVm2p23_4096ShShape`) shipped per-chip capstones covering
     single-circuit & 3-key zero-loss `ShardedTopo`, explicit `no-False` lifts of
     `CompiledIxVMOuterQrom` Section 4D, arbitrary `k`-hop / `8`-hop `IxVM-C + EP1`, and `8`-hop
     `Aggr + IxVM-C + EP1` across `Catalog`, `DynamicLink`, and `LinkedCheckEnv`.

7. **Section 6 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences**
   locking every public theorem strictly to `[propext, Classical.choice, Quot.sound]`.

## Honest Cryptographic Scope Boundary (`IX-8`)

All multi-circuit, sharded, and multi-hop theorems in this module hold strictly within the
**single-shared-QRO, explicit-attempt boundary**: every inner `IxVM`, `Frontend`, `Aggr`, and outer
`EP1` hop proof verified in the theorem statement is explicitly output by the quantum adversary and
checked against ONE shared finite ideal-sponge + Merkle quantum random oracle `H` after joint
pre-adversary honest classical keygen (`permOracleV pinnedOpY`). This file makes **no** claim of
recursive QROM extraction, hidden-inner `ChildKnowledgeAfter`, or quantum rewinding.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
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
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops MultiHopNarrowMirrorHolds)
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

private theorem le_fourCircuitStepMax_1 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  Nat.le_max_left _ _

private theorem le_fourCircuitStepMax_2 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_fourCircuitStepMax_3 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₃.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_fourCircuitStepMax_4 (B₁ B₂ B₃ B₄ : BatchBounds) :
    pinnedSpongeMaxSteps B₄.toBounds 32 ≤ fourCircuitStepMax B₁ B₂ B₃ B₄ :=
  (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_fourCircuitChunkMax_1 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  Nat.le_max_left _ _

private theorem le_fourCircuitChunkMax_2 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_fourCircuitChunkMax_3 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₃ B₃.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_fourCircuitChunkMax_4 (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys₃ : System Goldilocks Digest) (B₃ : BatchBounds)
    (sys₄ : System Goldilocks Digest) (B₄ : BatchBounds) :
    pinnedSpongeChunkMax sys₄ B₄.toBounds 3 32 ≤
      fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ :=
  (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_fourCircuitRowMax_1 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  Nat.le_max_left _ _

private theorem le_fourCircuitRowMax_2 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_fourCircuitRowMax_3 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
    pinnedSpongeRowMax sys₃ 3 3 ≤ fourCircuitRowMax sys₁ sys₂ sys₃ sys₄ :=
  (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_fourCircuitRowMax_4 (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest) :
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

private theorem le_multiHopInnerStepMax_in {k : ℕ} (B_in : BatchBounds)
    (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B_in.toBounds 32 ≤ multiHopInnerStepMax B_in B_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopInnerStepMax_hop {k : ℕ} (B_in : BatchBounds)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeMaxSteps (B_hops j).toBounds 32 ≤ multiHopInnerStepMax B_in B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeMaxSteps (B_hops i).toBounds 32)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

private theorem le_multiHopInnerChunkMax_in {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys_in B_in.toBounds 3 32 ≤
      multiHopInnerChunkMax sys_in B_in sys_hops B_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopInnerChunkMax_hop {k : ℕ}
    (sys_in : System Goldilocks Digest) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeChunkMax (sys_hops j) (B_hops j).toBounds 3 32 ≤
      multiHopInnerChunkMax sys_in B_in sys_hops B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeChunkMax (sys_hops i) (B_hops i).toBounds 3 32)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

private theorem le_multiHopInnerRowMax_in {k : ℕ}
    (sys_in : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys_in 3 3 ≤ multiHopInnerRowMax sys_in sys_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopInnerRowMax_hop {k : ℕ}
    (sys_in : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) (j : Fin k) :
    pinnedSpongeRowMax (sys_hops j) 3 3 ≤ multiHopInnerRowMax sys_in sys_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeRowMax (sys_hops i) 3 3)
    (Finset.mem_univ j)).trans (Nat.le_max_right _ _)

private theorem le_multiHopTwoInnerStepMax_1 {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B₁.toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopTwoInnerStepMax_2 {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeMaxSteps B₂.toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_multiHopTwoInnerStepMax_hop {k : ℕ}
    (B₁ B₂ : BatchBounds) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeMaxSteps (B_hops j).toBounds 32 ≤ multiHopTwoInnerStepMax B₁ B₂ B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeMaxSteps (B_hops i).toBounds 32)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_multiHopTwoInnerChunkMax_1 {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys₁ B₁.toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopTwoInnerChunkMax_2 {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) :
    pinnedSpongeChunkMax sys₂ B₂.toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_multiHopTwoInnerChunkMax_hop {k : ℕ}
    (sys₁ : System Goldilocks Digest) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (B_hops : Fin k → BatchBounds) (j : Fin k) :
    pinnedSpongeChunkMax (sys_hops j) (B_hops j).toBounds 3 32 ≤
      multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeChunkMax (sys_hops i) (B_hops i).toBounds 3 32)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem le_multiHopTwoInnerRowMax_1 {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys₁ 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  Nat.le_max_left _ _

private theorem le_multiHopTwoInnerRowMax_2 {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest) :
    pinnedSpongeRowMax sys₂ 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem le_multiHopTwoInnerRowMax_hop {k : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (sys_hops : Fin k → System Goldilocks Digest)
    (j : Fin k) :
    pinnedSpongeRowMax (sys_hops j) 3 3 ≤ multiHopTwoInnerRowMax sys₁ sys₂ sys_hops :=
  (Finset.le_sup (f := fun i => pinnedSpongeRowMax (sys_hops i) 3 3)
    (Finset.mem_univ j)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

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

/-! ### 1C. Probability Monotonicity, Finite-Index Union Bounds, & Multi-Keygen Combinators -/

private theorem measProb_congr_pred_full {S : Type*} [Fintype S]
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

private theorem avg_measProb_mono_full {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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

private theorem qrom61_two_term_le_max_full {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private theorem qrom63_5_two_term_le_max_full {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private noncomputable def singleKeygenCompFull {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedMats starkModel sys T))

private theorem queryBound_singleKeygenCompFull {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (singleKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T).QueryBound (fixedRootQueries starkModel sys T) :=
  queryBound_compileComp _ _ (queryBound_merkleRootComp spongeIface _)

private theorem run_singleKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (singleKeygenCompFull stepMax chunkMax rowMax sys T).run H =
      sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
  dsimp only [singleKeygenCompFull, sharedFixedRootH]
  rw [run_compileComp_eq _ _ H, run_merkleRootComp_eq,
    ← root_inputHasher_fixedMatsF s₀ starkModel sys T (sharedSpongeOracle stepMax chunkMax rowMax H)]

private noncomputable def twoKeygenCompFull {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (B₁ B₂ : BatchBounds) :
    OracleComp (fun _ : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (singleKeygenCompFull (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
    (twoCircuitRowMax sys₁ sys₂) sys₁ T₁).bind fun d₁ =>
    (singleKeygenCompFull (twoCircuitStepMax B₁ B₂) (twoCircuitChunkMax sys₁ B₁ sys₂ B₂)
      (twoCircuitRowMax sys₁ sys₂) sys₂ T₂).bind fun d₂ =>
      .pure (d₁, d₂)

private theorem queryBound_twoKeygenCompFull_1 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (twoKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂) :=
  (queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    ((queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem queryBound_twoKeygenCompFull_2 {fslots slots width : ℕ}
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) (B₁ B₂ : BatchBounds) :
    (twoKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ T₁ T₂ B₁ B₂).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₁ T₁) :=
  (queryBound_twoKeygenCompFull_1 sys₁ sys₂ T₁ T₂ B₁ B₂).mono (by omega)

private theorem run_twoKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (B₁ B₂ : BatchBounds)
    (H : TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) :
    (twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (twoCircuitStepMax B₁ B₂)
          (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H,
       sharedFixedRootH s₀ sys₂ T₂ (twoCircuitStepMax B₁ B₂)
          (twoCircuitChunkMax sys₁ B₁ sys₂ B₂) (twoCircuitRowMax sys₁ sys₂) H) := by
  simp [twoKeygenCompFull, OracleComp.run_bind, OracleComp.run_pure, run_singleKeygenCompFull s₀]

private noncomputable def threeKeygenCompFull {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    OracleComp (fun _ : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
    (threeCircuitRowMax sys₁ sys₂ sys₃) sys₁ T₁).bind fun d₁ =>
    (singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
      (threeCircuitRowMax sys₁ sys₂ sys₃) sys₂ T₂).bind fun d₂ =>
      (singleKeygenCompFull (threeCircuitStepMax B₁ B₂ B₃) (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃)
        (threeCircuitRowMax sys₁ sys₂ sys₃) sys₃ T₃).bind fun d₃ =>
        .pure (d₁, d₂, d₃)

private theorem queryBound_threeKeygenCompFull_1 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      ((queryBound_singleKeygenCompFull _ _ _ sys₃ T₃).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem queryBound_threeKeygenCompFull_2 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_threeKeygenCompFull_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

private theorem queryBound_threeKeygenCompFull_3 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (B₁ B₂ B₃ : BatchBounds) :
    (threeKeygenCompFull (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).QueryBound
        (fixedRootQueries starkModel sys₃ T₃ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂)) :=
  (queryBound_threeKeygenCompFull_1 sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).mono (by omega)

private theorem run_threeKeygenCompFull {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ sys₃ : System Goldilocks Digest)
    (T₁ T₂ T₃ : FixedTrace Goldilocks) (B₁ B₂ B₃ : BatchBounds)
    (H : ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ → PinnedSpongeAns fslots slots width) :
    (threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H =
      (sharedFixedRootH s₀ sys₁ T₁ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₂ T₂ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H,
       sharedFixedRootH s₀ sys₃ T₃ (threeCircuitStepMax B₁ B₂ B₃)
          (threeCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃) (threeCircuitRowMax sys₁ sys₂ sys₃) H) := by
  simp [threeKeygenCompFull, OracleComp.run_bind, OracleComp.run_pure, run_singleKeygenCompFull s₀]

private noncomputable def fourKeygenComp {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    OracleComp (fun _ : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest × Digest) :=
  let sM := fourCircuitStepMax B₁ B₂ B₃ B₄
  let cM := fourCircuitChunkMax sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄
  let rM := fourCircuitRowMax sys₁ sys₂ sys₃ sys₄
  (singleKeygenCompFull sM cM rM sys₁ T₁).bind fun d₁ =>
    (singleKeygenCompFull sM cM rM sys₂ T₂).bind fun d₂ =>
      (singleKeygenCompFull sM cM rM sys₃ T₃).bind fun d₃ =>
        (singleKeygenCompFull sM cM rM sys₄ T₄).bind fun d₄ =>
          .pure (d₁, d₂, d₃, d₄)

private theorem queryBound_fourKeygenComp_1 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  ((queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      (queryBound_singleKeygenCompFull _ _ _ sys₃ T₃).bind fun _ =>
        ((queryBound_singleKeygenCompFull _ _ _ sys₄ T₄).bind fun _ =>
          show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_fourKeygenComp_2 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  (queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

private theorem queryBound_fourKeygenComp_3 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₃ T₃ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            fixedRootQueries starkModel sys₄ T₄)) :=
  (queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

private theorem queryBound_fourKeygenComp_4 {fslots slots width : ℕ}
    (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds) :
    (fourKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).QueryBound
        (fixedRootQueries starkModel sys₄ T₄ +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_fourKeygenComp_1 sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).mono (by omega)

private theorem run_fourKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (sys₁ sys₂ sys₃ sys₄ : System Goldilocks Digest)
    (T₁ T₂ T₃ T₄ : FixedTrace Goldilocks) (B₁ B₂ B₃ B₄ : BatchBounds)
    (H : FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
      PinnedSpongeAns fslots slots width) :
    (fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H =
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
  simp [fourKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_singleKeygenCompFull s₀]

private noncomputable def multiKeygenComp {fslots slots width stepMax chunkMax rowMax : ℕ} :
    ∀ {k : ℕ}, (Fin k → System Goldilocks Digest) → (Fin k → FixedTrace Goldilocks) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) (Fin k → Digest)
  | 0, _, _ => .pure Fin.elim0
  | _ + 1, sys, T =>
    (singleKeygenCompFull stepMax chunkMax rowMax (sys 0) (T 0)).bind fun d0 =>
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
    refine (queryBound_singleKeygenCompFull _ _ _ (sys 0) (T 0)).bind fun _ => ?_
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
      run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private noncomputable def multiHopInnerKeygenComp {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    OracleComp (fun _ : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops =>
      PinnedSpongeAns fslots slots width) (Digest × (Fin k → Digest)) :=
  (singleKeygenCompFull (multiHopInnerStepMax B_in B_hops)
    (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
    (multiHopInnerRowMax sys_in sys_hops) sys_in T_in).bind fun d_in =>
    (multiKeygenComp (stepMax := multiHopInnerStepMax B_in B_hops)
      (chunkMax := multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
      (rowMax := multiHopInnerRowMax sys_in sys_hops) sys_hops T_hops).bind fun ds =>
      .pure (d_in, ds)

private theorem queryBound_multiHopInnerKeygenComp_in {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (multiHopInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys_in T_in B_in sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys_in T_in +
          ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j)) :=
  (queryBound_singleKeygenCompFull _ _ _ sys_in T_in).bind fun _ =>
    ((queryBound_multiKeygenComp sys_hops T_hops).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem queryBound_multiHopInnerKeygenComp_hop {fslots slots width k : ℕ}
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    (multiHopInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys_in T_in B_in sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel (sys_hops j) (T_hops j) +
          (fixedRootQueries starkModel sys_in T_in +
            ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sys_hops i) (T_hops i))) := by
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => fixedRootQueries starkModel (sys_hops i) (T_hops i)) (Finset.mem_univ j)
  exact (queryBound_multiHopInnerKeygenComp_in sys_in T_in B_in sys_hops T_hops B_hops).mono
    (by omega)

private theorem run_multiHopInnerKeygenComp {fslots slots width k : ℕ}
    (s₀ : Digest)
    (sys_in : System Goldilocks Digest) (T_in : FixedTrace Goldilocks) (B_in : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    (H : MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
      PinnedSpongeAns fslots slots width) :
    (multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H =
      (sharedFixedRootH s₀ sys_in T_in (multiHopInnerStepMax B_in B_hops)
          (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
          (multiHopInnerRowMax sys_in sys_hops) H,
       fun j : Fin k => sharedFixedRootH s₀ (sys_hops j) (T_hops j)
          (multiHopInnerStepMax B_in B_hops)
          (multiHopInnerChunkMax sys_in B_in sys_hops B_hops)
          (multiHopInnerRowMax sys_in sys_hops) H) := by
  simp [multiHopInnerKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]

private noncomputable def multiHopTwoInnerKeygenComp {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    OracleComp (fun _ : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × (Fin k → Digest)) :=
  let sM := multiHopTwoInnerStepMax B₁ B₂ B_hops
  let cM := multiHopTwoInnerChunkMax sys₁ B₁ sys₂ B₂ sys_hops B_hops
  let rM := multiHopTwoInnerRowMax sys₁ sys₂ sys_hops
  (singleKeygenCompFull sM cM rM sys₁ T₁).bind fun d₁ =>
    (singleKeygenCompFull sM cM rM sys₂ T₂).bind fun d₂ =>
      (multiKeygenComp (stepMax := sM) (chunkMax := cM) (rowMax := rM) sys_hops T_hops).bind
        fun ds => .pure (d₁, d₂, ds)

private theorem queryBound_multiHopTwoInnerKeygenComp_1 {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys₁ T₁ +
          (fixedRootQueries starkModel sys₂ T₂ +
            ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j))) :=
  (queryBound_singleKeygenCompFull _ _ _ sys₁ T₁).bind fun _ =>
    (queryBound_singleKeygenCompFull _ _ _ sys₂ T₂).bind fun _ =>
      ((queryBound_multiKeygenComp sys_hops T_hops).bind fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem queryBound_multiHopTwoInnerKeygenComp_2 {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) :
    (multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel sys₂ T₂ +
          (fixedRootQueries starkModel sys₁ T₁ +
            ∑ j : Fin k, fixedRootQueries starkModel (sys_hops j) (T_hops j))) :=
  (queryBound_multiHopTwoInnerKeygenComp_1 sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).mono
    (by omega)

private theorem queryBound_multiHopTwoInnerKeygenComp_hop {fslots slots width k : ℕ}
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds) (j : Fin k) :
    (multiHopTwoInnerKeygenComp (fslots := fslots) (slots := slots) (width := width)
      sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).QueryBound
        (fixedRootQueries starkModel (sys_hops j) (T_hops j) +
          (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂ +
            ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sys_hops i) (T_hops i))) := by
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => fixedRootQueries starkModel (sys_hops i) (T_hops i)) (Finset.mem_univ j)
  exact (queryBound_multiHopTwoInnerKeygenComp_1 sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).mono
    (by omega)

private theorem run_multiHopTwoInnerKeygenComp {fslots slots width k : ℕ}
    (s₀ : Digest)
    (sys₁ : System Goldilocks Digest) (T₁ : FixedTrace Goldilocks) (B₁ : BatchBounds)
    (sys₂ : System Goldilocks Digest) (T₂ : FixedTrace Goldilocks) (B₂ : BatchBounds)
    (sys_hops : Fin k → System Goldilocks Digest) (T_hops : Fin k → FixedTrace Goldilocks)
    (B_hops : Fin k → BatchBounds)
    (H : MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
      PinnedSpongeAns fslots slots width) :
    (multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H =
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
  simp [multiHopTwoInnerKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_singleKeygenCompFull s₀, run_multiKeygenComp s₀]

private theorem two_circuit_combine_full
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
        (runWithOracle H (advU ((twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sys₁ B₁ sys₂ B₂ → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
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
          (runWithOracle H (advU ((twoKeygenCompFull sys₁ sys₂ T₁ T₂ B₁ B₂).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_twoKeygenCompFull s₀])
  rw [hSumEq]
  exact avg_measProb_le_add_full hImp hBound₁ hBound₂

private theorem three_circuit_combine_full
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
        (runWithOracle H (advU ((threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBound₃ : (1 / (Fintype.card
        (ThreeCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₃ H)
        (runWithOracle H (advU ((threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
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
          (runWithOracle H (advU ((threeKeygenCompFull sys₁ sys₂ sys₃ T₁ T₂ T₃ B₁ B₂ B₃).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_threeKeygenCompFull s₀])
  rw [hSumEq]
  exact avg_measProb_le_add3_full hImp hBound₁ hBound₂ hBound₃

private theorem four_circuit_combine_qrom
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
        (runWithOracle H (advU ((fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H (advU ((fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBound₃ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₃ H)
        (runWithOracle H (advU ((fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₃)
    (hBound₄ : (1 / (Fintype.card
        (FourCircuitSpongeQuery sys₁ B₁ sys₂ B₂ sys₃ B₃ sys₄ B₄ →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₄ H)
        (runWithOracle H (advU ((fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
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
            (advU ((fourKeygenComp sys₁ sys₂ sys₃ sys₄ T₁ T₂ T₃ T₄ B₁ B₂ B₃ B₄).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_fourKeygenComp s₀])
  rw [hSumEq]
  exact avg_measProb_le_add4_full hImp hBound₁ hBound₂ hBound₃ hBound₄

private theorem multiHopInner_combine_qrom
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
          (advU ((multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b_in)
    (hBoundHop : ∀ j : Fin k, (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sys_in B_in sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P_hop j H)
        (runWithOracle H
          (advU ((multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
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
            (advU ((multiHopInnerKeygenComp sys_in T_in B_in sys_hops T_hops B_hops).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_multiHopInnerKeygenComp s₀])
  rw [hSumEq]
  have hHops := avg_measProb_le_sum_fin
    (PBad := fun H a => ∃ j : Fin k, P_hop j H a) (fun _ _ h => h) hBoundHop
  exact avg_measProb_le_add_full hImp hBoundIn hHops

private theorem multiHopTwoInner_combine_qrom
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
          (advU ((multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₁)
    (hBound₂ : (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P₂ H)
        (runWithOracle H
          (advU ((multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ b₂)
    (hBoundHop : ∀ j : Fin k, (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sys₁ B₁ sys₂ B₂ sys_hops B_hops →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (P_hop j H)
        (runWithOracle H
          (advU ((multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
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
            (advU ((multiHopTwoInnerKeygenComp sys₁ T₁ B₁ sys₂ T₂ B₂ sys_hops T_hops B_hops).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_multiHopTwoInnerKeygenComp s₀])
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
      measProb_congr_pred_full (fun a => by simp [B]) rfl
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
      measProb_congr_pred_full (fun a => by simp) rfl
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

private theorem verifiedIxVMProgram_cast_fullQrom {rowCap : Nat}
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

private theorem constraintsPlainOk_of_keyedPlainOk_fullQrom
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

private theorem lookupRows_lt_of_aiurProfile_fullQrom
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

private theorem lookupRows_lt_of_ixVm2p23_fullQrom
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

private theorem lookupRows_lt_of_aggr2p22_fullQrom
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

private structure DriverIxVMSetupFull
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

private theorem exists_driverIxVMSetupFull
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
    Nonempty (DriverIxVMSetupFull rowCap l cert ex entryIdx key sys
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
    verifiedIxVMProgram_cast_fullQrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_fullQrom hsys hcommit hplain hfixed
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

private structure FrontendSetupFull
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

private theorem exists_frontendSetupFull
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
    Nonempty (FrontendSetupFull rowCapF cF certF exF entryIdxF keyF sysF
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
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_fullQrom hsysF hcommitF hplainF hfixedF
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

section ShardedTopoQromHeadlines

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
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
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
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Single-Circuit Zero-Loss Full-Cap `61.5b` `ShardedTopo` Multi-Shard Standard-QRO Headline
(`PartitionGlue` + `TopoShardOrdered`, `VSet.{u}`):**
For ANY shard count `m : ℕ`, discharges `ShardedPartitionGluedOutcome` over `1` binding leaf +
`m` shard leaves verified against ONE shared standard QRO with **ZERO factor-of-`(m + 1)`
union-bound loss** (prefactor remains `7/8` with only `(m + 1) * NvV` in the query budget). -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sysV.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} (m : ℕ)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptBind : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind dV_H a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard dV_H a j)) ∧
          ∃ (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))],
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
  let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
  let rowMax := pinnedSpongeRowMax sysV 3 3
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV le_rfl le_rfl le_rfl (singleKeygenCompFull stepMax chunkMax rowMax sysV TV) default id 0
    (by simpa using queryBound_singleKeygenCompFull stepMax chunkMax rowMax sysV TV)
    (fun H => run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H)
    hfslots hslots hwidth hAdvU hψ0 (m + 1) (by simpa using hQV) hNvV
    (fun d a => attemptBind d a :: List.ofFn (attemptShard d a))
    (fun _ _ => by simp)
  have hSumEq :
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU ((singleKeygenCompFull stepMax chunkMax rowMax sysV TV).run H))
              (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_singleKeygenCompFull s₀])
  rw [hSumEq]
  refine (avg_measProb_mono_full (fun H a hBad => ?_) hV).trans_eq (by push_cast; ring)
  obtain ⟨hQB, hQS, bindRef, b, shardSpecs, dB, dS, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ :=
    hBad
  have hrun := run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H
  dsimp only
  rw [hrun]
  refine ⟨fun pa hmem => ?_, ?_⟩
  · rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB.1, hQB.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS j).1, (hQS j).2.1⟩
  · by_contra hAllFB
    push Not at hAllFB
    have hFBB := hAllFB (attemptBind (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a)
      List.mem_cons_self
    have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB
      (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB.2.1) hclB hFBB
    have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
      compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS j)
        (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS j).2.1) (hShards j).1
        (hAllFB (attemptShard (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a j)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact hNot (shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo)

/-- **Single-Circuit Zero-Loss Tightened `64.0b` (`IxVm2p23_4096ShShape`, `BatchLogDegLE 23`)
`ShardedTopo` Multi-Shard Standard-QRO Headline (`VSet.{u}`):**
ZERO factor-of-`(m + 1)` union-bound loss across `1` binding leaf + `m` shard leaves! -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sysV.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} (m : ℕ)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptBind : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind dV_H a) ∧
          BatchLogDegLE 23 (attemptBind dV_H a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j) ∧
            BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
          ∃ (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))],
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
  let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
  let rowMax := pinnedSpongeRowMax sysV 3 3
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    le_rfl le_rfl le_rfl (singleKeygenCompFull stepMax chunkMax rowMax sysV TV) default id 0
    (by simpa using queryBound_singleKeygenCompFull stepMax chunkMax rowMax sysV TV)
    (fun H => run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H)
    hfslots hslots (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 (m + 1) (by simpa using hQV) hNvV
    (fun d a => attemptBind d a :: List.ofFn (attemptShard d a))
    (fun _ _ => by simp)
  have hSumEq :
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU ((singleKeygenCompFull stepMax chunkMax rowMax sysV TV).run H))
              (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_singleKeygenCompFull s₀])
  rw [hSumEq]
  refine (avg_measProb_mono_full (fun H a hBad => ?_) hV).trans_eq (by push_cast; ring)
  obtain ⟨hQB, hDegB, hQS, bindRef, b, shardSpecs, dB, dS, hBindDe, hclB, hDigB, hShards, hTopo,
    hNot⟩ := hBad
  have hrun := run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H
  dsimp only
  rw [hrun]
  refine ⟨fun pa hmem => ?_, ?_⟩
  · rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB.1, hQB.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS j).1.1, (hQS j).1.2.1, (hQS j).2⟩
  · by_contra hAllFB
    push Not at hAllFB
    have hFBB := hAllFB (attemptBind (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a)
      List.mem_cons_self
    have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB.2.1) hclB hFBB
    have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
      compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS j).1
        (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS j).1.2.1) (hShards j).1
        (hAllFB (attemptShard (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a j)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact hNot (shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo)

section AggrShardedTopo

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Compiled Aggregator + Zero-Loss `ShardedTopo`
(`PartitionGlue` + `TopoShardOrdered`, `VSet.{u}`, ZERO `ChildKnowledgeAfter`!):**
composes `CompiledAggrStepWitness` (aggregator `kA`) with `(m + 1)`-leaf `ShardedPartitionGluedOutcome`
(`kV`, zero factor-of-`(m + 1)` loss via `*_shared_many`) over ONE shared standard QRO. -/
theorem compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap :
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
      {Q NvA NvV : ℕ} (m : ℕ)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptBind : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + (m + 1) * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1

  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV m hQA hQV hNvA hNvV attemptA attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_twoCircuitStepMax_1 BA BV)
    (le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (le_twoCircuitRowMax_1 sysA sysV)
    (twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (queryBound_twoKeygenCompFull_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
    hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (le_twoCircuitStepMax_2 BA BV)
    (le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (le_twoCircuitRowMax_2 sysA sysV)
    (twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (queryBound_twoKeygenCompFull_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
    hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a))
    (fun _ _ => by simp)
  refine ((two_circuit_combine_full s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans_eq
    (by push_cast; ring)).trans (qrom61_two_term_le_max_full (by positivity) (by positivity))
  obtain ⟨hQA_acc, hQB_acc, hQS_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW, shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
    hConcB (fun j => (hShards j).2) hConcS hTopo⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Compiled Aggregator + Zero-Loss `ShardedTopo` Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
      {Q NvA NvV : ℕ} (m : ℕ)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptBind : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + (m + 1) * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV m hQA hQV hNvA hNvV attemptA attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_twoCircuitStepMax_1 BA BV)
    (le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (le_twoCircuitRowMax_1 sysA sysV)
    (twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (queryBound_twoKeygenCompFull_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (le_twoCircuitStepMax_2 BA BV)
    (le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (le_twoCircuitRowMax_2 sysA sysV)
    (twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (queryBound_twoKeygenCompFull_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a))
    (fun _ _ => by simp)
  refine ((two_circuit_combine_full s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans_eq
    (by push_cast; ring)).trans (qrom63_5_two_term_le_max_full (by positivity) (by positivity))
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQS_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW, shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
    hConcB (fun j => (hShards j).2) hConcS hTopo⟩

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled Aggregator + Zero-Loss
`ShardedTopo` + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO factor-of-`(m + 1)` loss on `sysV`! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap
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
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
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
      {Q NvA NvV NvO : ℕ} (m : ℕ)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤
          2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptBind attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTA + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenCompFull_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.1) _
    (queryBound_threeKeygenCompFull_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 (m + 1)
    hQV hNvV (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.2) _
    (queryBound_threeKeygenCompFull_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans (le_max_right _ _)).trans hslots)
  refine (three_circuit_combine_full s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQA_acc, hQB_acc, hQS_acc, hQO_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysV TV (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysO TO (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Key Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape
+ Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled Aggregator + Zero-Loss `ShardedTopo` + Constructive
Bridge-Free EP1 `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1, ZERO factor-of-`(m + 1)`
loss on `sysV`! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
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
      {Q NvA NvV NvO : ℕ} (m : ℕ)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptBind attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTA + NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenCompFull_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.1) _
    (queryBound_threeKeygenCompFull_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.2) _
    (queryBound_threeKeygenCompFull_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_full s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQS_acc, hQO_acc, hDegO, aDig, bDig, bindRef, b,
    shardSpecs, dB, dS, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysV TV (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysO TO (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

end AggrShardedTopo

end ShardedTopoQromHeadlines

/-! ## Section 3: 4-Circuit Full-Stack Single-Shared-QRO (`Frontend + Compiled IxVM +
    Compiled Aggregator + Constructive EP1 LeanTiling2V1`) -/

/-- Unified 4-circuit full-cap (`~61.5b`-per-term) single-shared-QRO conclusion composing
`Frontend → IxonLite → Compiled IxVM`, a compiled-aggregator conclusion `AggrConcl`, and
constructive bridge-free EP1 `LeanTiling2V1` (`OuterTiling2NarrowMirrorLenientHolds`) over ONE
shared `FourCircuitSpongeQuery` with ZERO `ChildKnowledgeAfter` and ZERO `MirrorBridge`. -/
def FourCircuitFullStackQrom61_5Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {lV : TypedLinked} {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (idxA : Nat)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) (BO : BatchBounds)
    (baseO : Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  let stepMax := fourCircuitStepMax BF BV BA BO
  let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
  let rowMax := fourCircuitRowMax sysF sysV sysA sysO
  IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
  (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysF.fri.numQueries + 1)
      (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × Digest × Digest → ℕ →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvF NvV NvA NvO : ℕ}
    (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
    (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
    (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
      FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
        let ds := (dF_H, dV_H, dA_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
          (attemptF ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
          (attemptO ds a) ∧
        ∃ (dF dV : Digest16) (aDig bDig : Digest8),
          batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
             AggrConcl aDig bDig ∧
             OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))],
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let NTA := fixedRootQueries starkModel sysA TA
    let NTO := fixedRootQueries starkModel sysO TO
    (1 / (Fintype.card
        (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               AggrConcl aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123)

/-- Unified 4-circuit concrete `64.0b`-per-term (`BatchLogDegLE 23`) single-shared-QRO conclusion
composing `Frontend → IxonLite → Compiled IxVM`, a compiled-aggregator conclusion `AggrConcl`, and
constructive bridge-free EP1 `LeanTiling2V1` (`OuterTiling2NarrowMirrorLenientHolds`) over ONE
shared `FourCircuitSpongeQuery` with ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, and ZERO
static `hk` on EP1. -/
def FourCircuitFullStackQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {lV : TypedLinked} {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) (BO : BatchBounds)
    (baseO : Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := fourCircuitStepMax BF BV BA BO
  let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
  let rowMax := fourCircuitRowMax sysF sysV sysA sysO
  IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
  (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysF.fri.numQueries + 1)
      (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × Digest × Digest → ℕ →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvF NvV NvA NvO : ℕ}
    (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
    (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
    (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
      FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
        let ds := (dF_H, dV_H, dA_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
          (attemptF ds a) ∧
        BatchLogDegLE 23 (attemptF ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
          (attemptO ds a) ∧
        BatchLogDegLE 23 (attemptO ds a) ∧
        ∃ (dF dV : Digest16) (aDig bDig : Digest8),
          batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
             AggrConcl aDig bDig ∧
             OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))],
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let NTA := fixedRootQueries starkModel sysA TA
    let NTO := fixedRootQueries starkModel sysO TO
    (1 / (Fintype.card
        (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               AggrConcl aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2)

section FourCircuitFullStackQrom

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
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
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
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)} {idF : String → Except String Nat}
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
  (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
      ptrSlopeF rowCapF) 0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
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

include hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
  cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
  linkA unitA hEntryA hsysA hkeyA hplainCA hTA
  LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO

private theorem fourCircuit_qrom61_5_core
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_fourCircuitStepMax_1 BF BV BA BO)
    (le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_fourCircuitStepMax_2 BF BV BA BO)
    (le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_fourCircuitStepMax_3 BF BV BA BO)
    (le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_fourCircuitStepMax_4 BF BV BA BO)
    (le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
  refine (four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, hclF, hclV, hclA, hNot⟩ := hBad
  have hrun := run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQV_acc.2.1) hclV hFBV
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    hLiftA hw,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

private theorem fourCircuit_qrom64_core
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_fourCircuitStepMax_1 BF BV BA BO)
    (le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_fourCircuitStepMax_2 BF BV BA BO)
    (le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_fourCircuitStepMax_3 BF BV BA BO)
    (le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_fourCircuitStepMax_4 BF BV BA BO)
    (le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQO hNvO attemptO
  refine (four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, hclF, hclV, hclA, hNot⟩ := hBad
  have hrun := run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeF hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    hLiftA hw,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-16 `Catalog` (`.ixc`)
Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1 LeanTiling2V1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap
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
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-17 `DynamicLink` (DLC)
Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1 LeanTiling2V1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap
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
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-18 Mode 1/3a
`LinkedCheckEnv` Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap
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
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-16 `Catalog` (`.ixc`)
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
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
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-17 `DynamicLink` (DLC)
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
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
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-18 Mode 1/3a `LinkedCheckEnv`
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Zero-Loss `ShardedTopo`
Headline (`Frontend + (m + 1)-Leaf ShardedTopo IxVM + Compiled Aggregator + Constructive EP1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO factor-of-`(m + 1)` loss on `sysV`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ} (m : ℕ)
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptBind attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
               (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
                 (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO m hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptBind attemptA attemptO attemptShard _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_fourCircuitStepMax_1 BF BV BA BO)
    (le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (le_fourCircuitStepMax_2 BF BV BA BO)
    (le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 (m + 1)
    hQV hNvV (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (le_fourCircuitStepMax_3 BF BV BA BO)
    (le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (le_fourCircuitStepMax_4 BF BV BA BO)
    (le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
  refine (four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hQB_acc, hQS_acc, hQA_acc, hQO_acc, dF, aDig, bDig, bindRef, b, shardSpecs,
    dB, dS, hclF, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  let ds := (sharedFixedRootH s₀ sysF TF (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysV TV (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysA TA (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysO TO (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl hConcB, hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Zero-Loss `ShardedTopo` Headline:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1, ZERO factor-of-`(m + 1)`
loss on `sysV`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ} (m : ℕ)
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptBind attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
               (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
                 (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO m hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptBind attemptA attemptO attemptShard _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_fourCircuitStepMax_1 BF BV BA BO)
    (le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (le_fourCircuitStepMax_2 BF BV BA BO)
    (le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_fourCircuitStepMax_3 BF BV BA BO)
    (le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_fourCircuitStepMax_4 BF BV BA BO)
    (le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQO hNvO attemptO
  refine (four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQB_acc, hDegB, hQS_acc, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclF, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  let ds := (sharedFixedRootH s₀ sysF TF (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysV TV (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysA TA (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysO TO (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeF hQF_acc.2.1) hclF hFBF
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl hConcB, hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

end FourCircuitFullStackQrom

/-! ## Section 4: Explicit `no-False` Corollaries (`IxVMNoFalse*Collision`) Across All
    Multi-Circuit Standard-QRO Families -/

section ExplicitNoFalseQrom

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
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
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
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-! ### 4A. `IxVM + Constructive EP1` Explicit `no-False` Headlines -/

/-- **2-Circuit Single-Shared-QRO Full-Cap (`~61.0b`) `Check` `no-False` + Constructive Bridge-Free
`LeanTiling2V1` Option C (`SingleCircuit`) Headline:**
Explicit consumer `IxVMNoFalseRunCollision` + `OuterTiling2NarrowMirrorLenientHolds`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap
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
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes))],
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
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hQV_acc, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hQV_acc, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **2-Circuit Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) `CheckEnv` `no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C:**
Explicit consumer `IxVMNoFalseCheckEnvRunCollision` + `OuterTiling2NarrowMirrorLenientHolds`! -/
theorem compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))],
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
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Full-Cap (`~61.0b`) Two-Run `Binding + Check`
`no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C (zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap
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
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hQB_acc, hQA_acc, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hQB_acc, hQA_acc, dB, dA, hclB, hclA, fun ⟨hMir, hTwo⟩ =>
    hNot ⟨hMir, hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape +
IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) Two-Run `Binding + CheckEnv` `no-False` + Constructive
Bridge-Free `LeanTiling2V1` Option C (zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  refine ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA,
    fun ⟨hMir, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hMir, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-! ### 4B. `Aggr + IxVM` & `IxVM + Aggr + EP1` Explicit `no-False` Headlines -/

section AggrNoFalse

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Shape-16 `Catalog` + Two-Run `Binding + CheckEnv`
`no-False` Headline (ZERO `ChildKnowledgeAfter`, zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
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
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_catalog_vset_qrom61_strict_withCap (batchClaim := batchClaim) hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hWf hStep
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hQB_acc, hQV_acc, aDig, bDig, dB, dV, refClaimB, refClaimT, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  refine ⟨hQA_acc, hQB_acc, hQV_acc, aDig, bDig, dB, dV, hclA, hclB, hclV, fun ⟨hCat, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hCat, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-17 `DynamicLink` (DLC) + Two-Run `Binding + Check` `no-False` Headline
(ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap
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
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_dynamicLink_vset_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV hDLTrace
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, hclA, hclB, hclV,
    fun ⟨hDL, hTwo⟩ =>
      hNot ⟨hDL, hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-18 Mode 1/3a `LinkedCheckEnv` + Two-Run `Binding + CheckEnv` `no-False`
Headline (ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA
                   aDig bDig ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_linkedCheckEnv_vset_qrom63_5_strict_withCap (batchClaim := batchClaim) hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV hWf hStep
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  refine ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, hclA, hclB, hclV,
    fun ⟨hLk, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hLk, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `IxVM + Aggr (Catalog) + Constructive EP1`
Explicit `CheckEnv` `no-False` Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap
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
    (hTO : fixedTraceOk sysO TO = true)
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
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤
          2 ^ 123)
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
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
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hfriO hadmO hpinOkO hmainOkO hWf hStep
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hQV_acc, hQO_acc, aDig, bDig, dV, refClaim, refRoleBytes, refConstBytes, rt,
    falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hQV_acc, hQO_acc, aDig, bDig, dV, hclA, hclV, fun ⟨hCat, hConc, hMir⟩ =>
    hNot ⟨hCat, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

/-- **3-Key Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23 + Ep1V6Tiling2SingleShape`,
`BatchLogDegLE 23`) `IxVM + Aggr (DynamicLink DLC) + Constructive EP1` Explicit `CheckEnv`
`no-False` Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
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
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeA hshapeV hshapeO hDLTrace
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV,
    fun ⟨hDL, hConc, hMir⟩ =>
      hNot ⟨hDL, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

/-! ### 4C. 4-Circuit `Frontend + IxVM + Aggr + EP1` Explicit `no-False` Headlines -/

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Explicit `CheckEnv`
`no-False` Headline (`Frontend + IxVM + Aggr (Catalog) + Constructive EP1`):**
Explicitly extracts `IxVMNoFalseCheckEnvRunCollision` alongside `FrontendIxVMComposedConclusion`,
`QromAggrCatalogConclusion`, and `OuterTiling2NarrowMirrorLenientHolds` over ONE shared QRO! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {idF : String → Except String Nat}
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
    (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
        ptrSlopeF rowCapF) 0 = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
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
    (hTO : fixedTraceOk sysO TO = true)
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
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV, hBound⟩ :=
    compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hfriO hadmO hpinOkO hmainOkO hWf hStep
  refine ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO)
  obtain ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclF, hclV, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, hclF, hclV, hclA,
    fun ⟨hFE, hCat, hMir⟩ =>
      hNot ⟨hFE, hFE.2.2.2.1 refClaim refRoleBytes refConstBytes rt falseAddr hFalse, hCat, hMir⟩⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23 + IxVm2p23 +
Aggr2p22 + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Explicit `CheckEnv` `no-False` Headline:**
Explicitly extracts `IxVMNoFalseCheckEnvRunCollision` alongside `FrontendIxVMComposedConclusion`,
`QromAggrCatalogConclusion`, and `OuterTiling2NarrowMirrorLenientHolds` over ONE shared QRO! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {idF : String → Except String Nat}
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
    (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
        ptrSlopeF rowCapF) 0 = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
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
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV, hBound⟩ :=
    compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeF hshapeV hshapeA hshapeO hWf hStep
  refine ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclF, hclV, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, hclF, hclV, hclA, fun ⟨hFE, hCat, hMir⟩ =>
      hNot ⟨hFE, hFE.2.2.2.1 refClaim refRoleBytes refConstBytes rt falseAddr hFalse, hCat, hMir⟩⟩

end AggrNoFalse

end ExplicitNoFalseQrom

/-! ## Section 5: Explicit-Chain `k`-Hop (`compactFourHops = 4` & `maxAiurHops = 8`)
    Single-Shared-QRO Headlines (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`) -/

/-- Unified explicit-chain `k`-hop full-cap (`~61.5b`-per-term) single-shared-QRO conclusion
composing Compiled `IxVM` (`VSet.{u}`) with an arbitrary `k`-hop constructive bridge-free
`LeanTiling2V1` outer chain (`MultiHopNarrowMirrorHolds`) over ONE shared
`MultiHopWithInnerSpongeQuery` with exact uninflated `(k + 1)`-term sum bound.
Honest scope: all `k` hop proofs `attemptO ds a j` are explicitly output by the quantum adversary
(ZERO `ChildKnowledgeAfter` quantum rewinding overclaiming). -/
def MultiHopIxVMQrom61_5Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ^ 2 ≤ 2 ^ 123)
    (_hQO : ∀ j : Fin k, (Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i))) ^ 2 ≤ 2 ^ 123)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        (∀ j : Fin k, QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
          H (dO_H j) (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          (∀ j : Fin k, QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion composing Compiled `IxVM`
(`VSet.{u}`) with an arbitrary `k`-hop constructive bridge-free `LeanTiling2V1` outer chain
(`MultiHopNarrowMirrorHolds`) over ONE shared `MultiHopWithInnerSpongeQuery`. -/
def MultiHopIxVMQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion composing Compiled Aggregator
(`AggrConcl`), Compiled `IxVM` (`VSet.{u}`), and an arbitrary `k`-hop constructive bridge-free
`LeanTiling2V1` outer chain (`MultiHopNarrowMirrorHolds`) over ONE shared
`MultiHopWithTwoInnerSpongeQuery` (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!). -/
def MultiHopAggrIxVMQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := multiHopTwoInnerStepMax BA BV BO
  let chunkMax := multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO
  let rowMax := multiHopTwoInnerRowMax sysA sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvA NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysV TV +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysA TA +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptA attemptV : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dA_H, dV_H, dO_H)
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ (aDig bDig : Digest8) (dV : Digest16),
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (AggrConcl aDig bDig ∧
             IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTA := fixedRootQueries starkModel sysA TA
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvA + 2 * NTA + ((NTV + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((NTA + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTA + NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

section ExplicitMultiHopQrom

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
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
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
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled
`IxVM` (`VSet.{u}`) + Constructive Bridge-Free `LeanTiling2V1` (`MultiHopNarrowMirrorHolds`):**
ZERO `ChildKnowledgeAfter`, ZERO `OuterTiling2SingleMirrorBridge`, exact uninflated `(k + 1)`-term
sum bound over ONE shared `MultiHopWithInnerSpongeQuery`! -/
theorem compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j : Fin k, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j : Fin k, (sysO j).admissible = true)
    (hpinOkO : ∀ j : Fin k,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hadmO j)).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_multiHopInnerStepMax_in BV BO)
    (le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (le_multiHopInnerRowMax_in sysV sysO)
    (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) ^ 2) /
            (2 : ℝ) ^ 123) := fun j =>
    ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ (sysO j) (TO j) (BO j)
      (hadmO j) (hmainOkO j) (hTO j)
      (le_multiHopInnerStepMax_hop BV BO j)
      (le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (le_multiHopInnerRowMax_hop sysV sysO j)
      (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots hwidth hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
      (hfriO j) (hpinOkO j) ((le_max_right _ _).trans hslots)
  refine (multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno => hcon.2 j ⟨(hQO_acc j).1, (hQO_acc j).2.1, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j) (hFBO j)⟩

/-- **Concrete 4-Hop (`compactFourHops = 4`) Explicit-Chain Single-Shared-QRO Full-Cap
(`~61.5b`-per-term) Compiled `IxVM` + Constructive Bridge-Free `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    {sysO : Fin compactFourHops → System Goldilocks Digest}
    {TO : Fin compactFourHops → FixedTrace Goldilocks}
    {BO : Fin compactFourHops → BatchBounds}
    (LO : (j : Fin compactFourHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j, (sysO j).admissible = true)
    (hpinOkO : ∀ j,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV compactFourHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    compactFourHops LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO

/-- **Concrete 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS = 8`) Explicit-Chain Single-Shared-QRO
Full-Cap (`~61.5b`-per-term) Compiled `IxVM` + Constructive Bridge-Free `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j, (sysO j).admissible = true)
    (hpinOkO : ∀ j,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` +
per-hop `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled `IxVM` + Constructive `LeanTiling2V1`:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopInnerStepMax_in BV BO)
    (le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (le_multiHopInnerRowMax_in sysV sysO)
    (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (le_multiHopInnerStepMax_hop BV BO j)
      (le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (le_multiHopInnerRowMax_hop sysV sysO j)
      (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 (hQO j) (hNvO j)
      (fun ds a => attemptO ds a j)
  refine (multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Concrete 4-Hop (`compactFourHops = 4`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term (`IxVm2p23` + 4× `Ep1V6Tiling2SingleShape`) Compiled `IxVM` + `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin compactFourHops → System Goldilocks Digest}
    {TO : Fin compactFourHops → FixedTrace Goldilocks}
    {BO : Fin compactFourHops → BatchBounds}
    (LO : (j : Fin compactFourHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV compactFourHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV compactFourHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

/-- **Concrete 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS = 8`) Explicit-Chain Single-Shared-QRO
Concrete `64.0b`-per-term (`IxVm2p23` + 8× `Ep1V6Tiling2SingleShape`) Compiled `IxVM` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

section AggrMultiHopQrom64

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)
  {BA BV : BatchBounds}
  (hshapeA : Aggr2p22_16ShShape sysA BA)
  (hshapeV : IxVm2p23_4096ShShape sysV BV)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV

private theorem multihop_aggr_ixvm_qrom64_core
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base) AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_multiHopTwoInnerStepMax_1 BA BV BO)
    (le_multiHopTwoInnerChunkMax_1 sysA BA sysV BV sysO BO)
    (le_multiHopTwoInnerRowMax_1 sysA sysV sysO)
    (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) Prod.fst _
    (queryBound_multiHopTwoInnerKeygenComp_1 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst
      (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopTwoInnerStepMax_2 BA BV BO)
    (le_multiHopTwoInnerChunkMax_2 sysA BA sysV BV sysO BO)
    (le_multiHopTwoInnerRowMax_2 sysA sysV sysO)
    (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) (fun p => p.2.1) _
    (queryBound_multiHopTwoInnerKeygenComp_2 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H
            let d := dout.2.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopTwoInnerStepMax BA BV BO)
                (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
                (multiHopTwoInnerRowMax sysA sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (le_multiHopTwoInnerStepMax_hop BA BV BO j)
      (le_multiHopTwoInnerChunkMax_hop sysA BA sysV BV sysO BO j)
      (le_multiHopTwoInnerRowMax_hop sysA sysV sysO j)
      (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
      (default, default, fun _ => default) (fun p => p.2.2 j) _
      (queryBound_multiHopTwoInnerKeygenComp_hop sysA TA BA sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2.2 j)
        (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
      hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
      hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
  refine (multiHopTwoInner_combine_qrom s₀ sysA TA BA sysV TV BV sysO TO BO hA hV hO
    fun H a hBad => ?_)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysA TA (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        sharedFixedRootH s₀ sysV TV (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete `64.0b`-per-term Shape-16
`Catalog` (`.ixc`) + Compiled `IxVM` + Constructive `LeanTiling2V1` Headline (ZERO
`ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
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
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    k LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM` + Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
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
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hWf hStep

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-17 `DynamicLink` (DLC) + Compiled `IxVM` + Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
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
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-18 Mode 1/3a `LinkedCheckEnv` + Compiled `IxVM` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end AggrMultiHopQrom64

end ExplicitMultiHopQrom


/-! ## Section 5B: Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Full-Stack, `ShardedTopo`,
    Explicit `no-False`, & Explicit-Chain Multi-Hop Standard-QRO Capstones
    (`_withCap_fused_stream_fromExport_perChip`) -/

/-- Bundled per-chip fused + stream-eliminated (`IxVM-C`) driver setup facts reused across
`CompiledIxVMFullQrom` and `CompiledIxVMShippedOuterQrom`. -/
structure DriverIxVMSetupPerChipFull
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key)
  hImported : (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
    false true = true
  L : ProgramLink l.prepared.environment.source l.entry key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
    entryIdx (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

/-- Constructs `DriverIxVMSetupPerChipFull` from the shipped per-chip fused + stream-eliminated
driver hypotheses (`buildFromExportPerChip`, `formalKeyOfCertPerChip`,
`checkCompiledIxVMKeyPinPerChip`, `CertifiedIxVMLinkedBelowStream`). -/
theorem exists_driverIxVMSetupPerChipFull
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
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
    Nonempty (DriverIxVMSetupPerChipFull rowCap l pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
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
    verifiedIxVMProgram_cast_fullQrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_fullQrom hsys hcommit hplain hfixed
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

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion for shipped per-chip
`IxVM-C` (`CompiledCertOfPerChip`, `IxVMKeyPinFactsPerChip`). -/
def MultiHopIxVMQrom64ConclusionPerChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion for shipped per-chip
`IxVM-C` (`CompiledCertOfPerChip`, `IxVMKeyPinFactsPerChip`). -/
def MultiHopAggrIxVMQrom64ConclusionPerChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := multiHopTwoInnerStepMax BA BV BO
  let chunkMax := multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO
  let rowMax := multiHopTwoInnerRowMax sysA sysV sysO
  IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvA NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysV TV +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysA TA +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptA attemptV : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dA_H, dV_H, dO_H)
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ (aDig bDig : Digest8) (dV : Digest16),
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (AggrConcl aDig bDig ∧
             IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTA := fixedRootQueries starkModel sysA TA
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvA + 2 * NTA + ((NTV + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((NTA + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTA + NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

section FullQromPerChip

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
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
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

/-- **Shipped Per-Chip (`IxVM-C`) Single-Circuit Zero-Loss `ShardedTopo` Standard-QRO Concrete
`64.0b` (`IxVm2p23_4096ShShape`, `BatchLogDegLE 23`):** ZERO factor-of-`(m + 1)` union-bound loss
across `1` binding leaf + `m` shard leaves. -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sysV.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} (m : ℕ)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptBind : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind dV_H a) ∧
          BatchLogDegLE 23 (attemptBind dV_H a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j) ∧
            BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
          ∃ (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))],
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
  let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
  let rowMax := pinnedSpongeRowMax sysV 3 3
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    le_rfl le_rfl le_rfl (singleKeygenCompFull stepMax chunkMax rowMax sysV TV) default id 0
    (by simpa using queryBound_singleKeygenCompFull stepMax chunkMax rowMax sysV TV)
    (fun H => run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H)
    hfslots hslots (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 (m + 1) (by simpa using hQV) hNvV
    (fun d a => attemptBind d a :: List.ofFn (attemptShard d a))
    (fun _ _ => by simp)
  have hSumEq :
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU ((singleKeygenCompFull stepMax chunkMax rowMax sysV TV).run H))
              (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [run_singleKeygenCompFull s₀])
  rw [hSumEq]
  refine (avg_measProb_mono_full (fun H a hBad => ?_) hV).trans_eq (by push_cast; ring)
  obtain ⟨hQB, hDegB, hQS, bindRef, b, shardSpecs, dB, dS, hBindDe, hclB, hDigB, hShards, hTopo,
    hNot⟩ := hBad
  have hrun := run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H
  dsimp only
  rw [hrun]
  refine ⟨fun pa hmem => ?_, ?_⟩
  · rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB.1, hQB.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS j).1.1, (hQS j).1.2.1, (hQS j).2⟩
  · by_contra hAllFB
    push Not at hAllFB
    have hFBB := hAllFB (attemptBind (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a)
      List.mem_cons_self
    have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB.2.1) hclB hFBB
    have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
      compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS j).1
        (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS j).1.2.1) (hShards j).1
        (hAllFB (attemptShard (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a j)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact hNot (shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo)

/-- **Shipped Per-Chip (`IxVM-C`) 2-Circuit Single-Shared-QRO Concrete `~63.5b`
(`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) `CheckEnv` `no-False`
+ Constructive Bridge-Free `LeanTiling2V1` Option C:** lifts
`CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))],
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
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **Shipped Per-Chip (`IxVM-C`) 2-Circuit Three-Attempt Single-Shared-QRO Concrete `~63.5b`
Two-Run `Binding + CheckEnv` `no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C:**
lifts `CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  refine ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA,
    fun ⟨hMir, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hMir, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **Shipped Per-Chip (`IxVM-C`) Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term (`IxVm2p23` + `k`× `Ep1V6Tiling2SingleShape`) Compiled `IxVM-C` + `LeanTiling2V1`:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopInnerStepMax_in BV BO)
    (le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (le_multiHopInnerRowMax_in sysV sysO)
    (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (le_multiHopInnerStepMax_hop BV BO j)
      (le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (le_multiHopInnerRowMax_hop sysV sysO j)
      (multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 (hQO j) (hNvO j)
      (fun ds a => attemptO ds a j)
  refine (multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Compiled `IxVM-C` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

section AggrFullQromPerChip

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-- **Shipped Per-Chip (`IxVM-C`) 3-Key Single-Shared-QRO Concrete `64.0b`-per-term
(`Aggr2p22_16ShShape + IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`)
Compiled Aggregator + Zero-Loss `ShardedTopo` + Constructive Bridge-Free EP1 `LeanTiling2V1`:**
completes all 4 production root shapes for `IxVM-C` alongside `CompiledIxVMOuterQrom` Section 4D! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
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
      {Q NvA NvV NvO : ℕ} (m : ℕ)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptBind attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTA + NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_threeCircuitStepMax_1 BA BV BO)
    (le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_1 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (queryBound_threeKeygenCompFull_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (le_threeCircuitStepMax_2 BA BV BO)
    (le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_2 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.1) _
    (queryBound_threeKeygenCompFull_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (le_threeCircuitStepMax_3 BA BV BO)
    (le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (le_threeCircuitRowMax_3 sysA sysV sysO)
    (threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.2) _
    (queryBound_threeKeygenCompFull_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2)
      (run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (three_circuit_combine_full s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQS_acc, hQO_acc, hDegO, aDig, bDig, bindRef, b,
    shardSpecs, dB, dS, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysV TV (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysO TO (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **Shipped Per-Chip (`IxVM-C`) 3-Key Single-Shared-QRO Concrete `64.0b`-per-term
(`Aggr2p22 + IxVm2p23 + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) `IxVM-C + Aggr (DynamicLink DLC)
+ Constructive EP1` Explicit `CheckEnv` `no-False` Headline:** lifts
`CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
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
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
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
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeA hshapeV hshapeO hDLTrace
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV,
    fun ⟨hDL, hConc, hMir⟩ =>
      hNot ⟨hDL, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

private theorem multihop_aggr_ixvm_qrom64_core_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base) AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (le_multiHopTwoInnerStepMax_1 BA BV BO)
    (le_multiHopTwoInnerChunkMax_1 sysA BA sysV BV sysO BO)
    (le_multiHopTwoInnerRowMax_1 sysA sysV sysO)
    (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) Prod.fst _
    (queryBound_multiHopTwoInnerKeygenComp_1 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst
      (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopTwoInnerStepMax_2 BA BV BO)
    (le_multiHopTwoInnerChunkMax_2 sysA BA sysV BV sysO BO)
    (le_multiHopTwoInnerRowMax_2 sysA sysV sysO)
    (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) (fun p => p.2.1) _
    (queryBound_multiHopTwoInnerKeygenComp_2 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg (fun p => p.2.1)
      (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H
            let d := dout.2.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopTwoInnerStepMax BA BV BO)
                (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
                (multiHopTwoInnerRowMax sysA sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (le_multiHopTwoInnerStepMax_hop BA BV BO j)
      (le_multiHopTwoInnerChunkMax_hop sysA BA sysV BV sysO BO j)
      (le_multiHopTwoInnerRowMax_hop sysA sysV sysO j)
      (multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
      (default, default, fun _ => default) (fun p => p.2.2 j) _
      (queryBound_multiHopTwoInnerKeygenComp_hop sysA TA BA sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2.2 j)
        (run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
      hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
      hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
  refine (multiHopTwoInner_combine_qrom s₀ sysA TA BA sysV TV BV sysO TO BO hA hV hO
    fun H a hBad => ?_)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysA TA (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        sharedFixedRootH s₀ sysV TV (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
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
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-17 `DynamicLink` (DLC) + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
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
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-18 Mode 1/3a `LinkedCheckEnv` + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end AggrFullQromPerChip

end FullQromPerChip

/-! ## Section 6: Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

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

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.exists_driverIxVMSetupPerChipFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_driverIxVMSetupPerChipFull

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip

end Refine.EndToEnd.CompiledIxVMFullQrom
