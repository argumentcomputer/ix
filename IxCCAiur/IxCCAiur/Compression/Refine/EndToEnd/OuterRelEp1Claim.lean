import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.SetupAndBounds
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.SingleHop
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.MultiHop
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.ControlsAndNarrow

/-! # Post-Setup Relativized-ROM EP1 Claim Extraction (`Refine.EndToEnd.OuterRelEp1Claim`)

Combines:
- the concrete sequential weak pinned verifier `Ix.Cert.Aggr.FixedCheckM.fixedCheckWeakM` /
  `twoKeyEntryRecSystemWeakM` (eliminating the existential inner verifiers `(vA, vV)`),
- the setup-log-prefix-guarded interface `Ix.Cert.Aggr.RelativizedRomSetup.RelativizedAfter`
  (guarding child verification by `Outcome setup [] k l₀` and `l₀ <+: l`),
- the unified 1-hop (`Refine.EndToEnd.OuterRelExtract`) and `(m + 1)`-hop
  (`Refine.EndToEnd.MultiHopRelExtract`) relativized-ROM recursion engines (eliminating
  `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter`, with no depth, branching-factor, or node-count
  blowup), and
- the claim-binding, key-pinning standalone Endpoint 1 verifiers and bridges of
  `Refine.EndToEnd.CompiledIxVMOuterEp1Claim` (`verifyEp1ClaimCompactPinned`,
  `verifyEp1ClaimBalancedPinned`, `verifyEp1ClaimTiling2CompactPinned`, and
  `verifyEp1ClaimTiling2BalancedPinned`).

## Why `OuterRelExtract` and `MultiHopRelExtract` Left `(vA, vV)` and `Relativized` Unguarded

`OuterRelExtract` and `MultiHopRelExtract` invoke
`Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`, which existentially
quantifies `(vA, vV)` from CertiFRI's
`verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`, and they
use `RelativizedRom.Relativized` without a setup-log prefix guard `l₀ <+: l`. Because an in-circuit
recursive verifier does not re-hash the fixed traces `TA` and `TV`, those Merkle-root queries live
in the setup log `l₀` produced by `twoKeySetup` (and `midHopsSetup` for intermediate hops) rather
than inside per-child `calls` tables.

This module replaces both:
1. `(vA, vV)` are fixed directly to `FixedCheckM.fixedCheckWeakM` via
   `computesByteVerifier_fixedCheckWeakM`, `fixedCheckWeakM_sim_tight`,
   `twoKeyWeakM_simKnowledgeSoundLoad`, and `twoKeyEntryRecSystemWeakM` (so no existential
   `vA, vV` appears in any theorem).
2. `OuterRelativizedAfter` and `MultiHopRelativizedAfter` guard `outerStays`, `finalStays`,
   `midStays`, and `innerRel : RelativizedAfter setup _` by `Outcome setup [] k l₀` and `l₀ <+: l`,
   while providing direct adapters `of_outerRelativized`, `of_multiHopRelativized` (via
   `RelativizedAfter.of_relativized`), and `of_innerPrefix` (lifting `RelativizedAfter` from a
   prefix setup such as `twoKeySetup`).

## 4-Hop Stage-1 Pinning, Deployed Ladder Shape Alignment, and Non-Opaque `specFinal`

In `CompiledIxVMOuterEp1Claim`, the legacy `MultiHopExtractConclusion` parameterizes all 4 hops as
`Fin 4 → ShippedNarrowHop` (`stage1Pinning = false`) and existentially hides `pkg.spec`, while its
deployed-shape model (`DeployedTiling2MidHops`, `DeployedTiling2TerminalAligned`,
`Ep1Tiling2DeployedShapeMatches`) matches `tools/ep1-tiling2/outer-meta.json` directly: wide
`CompressWrap` hop 1 (`ShippedSegPinnedHop`, `SegOuterLink`, `stage1Pinning = true`,
`tiling2_claim_shape = null`, channel `1`, `entry_fn_index = 0`) + chunked `FixedHop` hops 2–3
(`ShippedMixedStrictPinnedHop`, `stage1Pinning = true`, `shard_width = 12`, channels `2^34 + 1`,
`2^35 + 1`) + width-20 transparent terminal `FixedHop` hop 4 (`stage1Pinning = false`,
`"compact-lb5"` or `"balanced-lb5"`, `logBlowup = 5`, supporting both
`ShippedMixedStrictTransparentHop` and `ShippedSingleTransparentHop` with `balance = false` via
`ep1Tiling2OuterClaims_liveClaimHolds_mixed` and `ep1Tiling2OuterClaims_liveClaimHolds_single`).
Here, the general 4-hop `lean-tiling2-v1` theorems remain parametric over `mid : Fin 3 →
MidHopPinnedSpec` (`stage1Pinning = true`, `logBlowup = 4`, strong `fixedCheckOf` verifiers), and
the deployed-shape corollaries instantiate `mid := deployed.toMid` directly on
`deployed : DeployedTiling2MidHops` with `DeployedTiling2TerminalAligned` so no 4-hop shape gap
survives; both instantiate `multiHop_relativizedAfter_extract_of_bounds` directly on the concrete
`(outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt ...` so `specFinal` is not opaque and
the frame-level strict `verifyCompactSingleBytesOf` predicate binds `claimBytes` and `compactBytes`
directly.

## Remaining Explicit Trust Boundaries

- **`OuterRelativizedAfter` / `MultiHopRelativizedAfter` remain explicit hypotheses:** specifically
  `outerStays` / `midStays` / `finalStays` and `innerRel : RelativizedAfter setup _` (and the
  oracle-consistent call-table predicate `ValidTreeOracleConsistent` / logged-call predicate
  `ValidTreeCallsLogged`) stay explicit until an oracle-parametric verifier bridge discharges them
  against the executed recursive verifier circuits.
- **Outer and intermediate verifier computations:** `vO` (for `fixedSingleCheckOf`) and `vmMid`
  (for strong multi-arity `fixedCheckOf` at `lb = 4`) still come from CertiFRI's existing
  single-outer and `MultiAritySim` soundness theorems; only the inner two-key weak verifiers
  `(vA, vV)` are specialized to the concrete `FixedCheckM.fixedCheckWeakM`.
- **Concrete oracle vs. ROM oracle, key/circuit links, and claim policy:** `verifyEp1Claim*Pinned`
  executes against the concrete `keyedDigest`. The frame-acceptance facts hold unconditionally for
  the executed verifier; the extraction bounds remain conditional on the explicit `OuterLink` /
  `ShippedMixedStrictTransparentHop` / `ShippedSingleTransparentHop`, `MidHopPinnedSpec`,
  `PinnedMidKeysBindPins`, `Ep1Tiling2TerminalRootSpec`, `StaticPolicy`, `DigestLink`,
  `InnerAggrKeyBound`, `frontAutoCertified`, `linkTypedWithEnv`, and `buildFromExportPerChip`
  hypotheses.

All declarations list their type and hypothesis binders explicitly (no section `variable`s).
-/
