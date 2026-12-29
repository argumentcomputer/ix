import Lake
open System Lake DSL

/-!
# IxDE Gate G3 Standalone Lakefile (`IxDE/lakefile.ns.lean`)

Builds and tests the Gate G3 Recursive Global-Ambition `IxNS` package (`ZERO JSON`,
standard axioms `[propext, Classical.choice, Quot.sound]` only, `--wfail`):
- `IxDE.IxNS.Hcbpt`   (canonical bijective `Lean.Name` segment encoding, frozen `/v1` RFC 7693
                       `personal` tags, 512-bit Crit-Bit Patricia `H-CBPT` `F8 40..42`, eager
                       pruning, hierarchical per-segment `NsHierTrie`, and `513 B` `Ix.Margin` bridge)
- `IxDE.IxNS.Types`   (`E8 20..23`, `EA 00..01`, authority-polymorphic `EA 07` `EpochCheckpointV1`,
                       `SigAlg` `F9 20..22`, `.governanceClawback` + `PendingClawback`,
                       `DelegationCovenant`, `SubtreePredicate`)
- `IxDE.IxNS.Auth`    (fail-closed transition validator: `.governanceClawback`, `.irrevocable`,
                       `.parentRevocable`, KERI `nextKeyDigest` pre-rotation, monotonic `policySeq`,
                       monotonic `SubtreePredicate`, prefix confinement, `validUntil`, `EA 01` DRL)
- `IxDE.IxNS.Resolve` (recursive longest-prefix resolution across `.in.*` overlay, active zone
                       `H-CBPT`, `E8 21` delegations, `ix.lock.ixon` pins + Nix `follows` overrides,
                       alternate-root credible exit, POSIX & HTTPS projections)
- `IxDE.IxNS.EnvHash` (canonically sorted `EnvHash`, conflict-surfacing 3-way `@[simp]` & typeclass
                       instance merge, zero-recheck global `ixde rename` + `IxDE.Store.cascadeRenameOp`,
                       `@[expose]`-aware `B2M16` `AffectedConsumer` closure)
- `IxDE.IxNS.Notary`  (pure Stage-0b blind notary state machine, `409 Conflict` returning latest
                       `EA 07`, high-water-mark anti-rollback, self-verifying equivocation fraud-proof
                       detector, & runnable `ixde-notary` CLI)
- `IxDE.IxNS.Proof`   (kernel-proved soundness theorems + axiom & zero-JSON hygiene fences)
- `IxDETests.IxNSTest` (`ixde-ixns-test`: `D09` 9-control adversarial matrix, Use Cases 1–6,
                        canonical golden byte fixtures, & P0/P1/P2 adversarial regressions)

Run from repository root:
  `lake -f IxDE/lakefile.ns.lean build --wfail`
  `lake -f IxDE/lakefile.ns.lean exe ixde-ixns-test`
-/

package «ixde-ns» where
  version := v!"0.7.0"
  allowNonModules := true
  moreLinkArgs :=
    if System.Platform.isLinux then
      #["-Wl,--allow-shlib-undefined", "-Wl,-rpath,$ORIGIN/../lib"]
    else #[]

require cryptix from "../Cryptix"
require Blake3 from "vendor/Blake3"
require batteries from git
  "https://github.com/leanprover-community/batteries" @ "v4.37.0"
require «ix-ck» from "IxCK"

-- Non-default: resolves only the lightweight `Ix.*` modules imported by `IxDE.*`
-- (`Ix.Address`, `Ix.TagRegistry`, `Ix.Version`, `Ix.Merkle`, `Ix.Crypto.Blake2b512`,
--  `Ix.Crypto.Hcbpt512`). ZERO Mathlib, ZERO JSON!
lean_lib Ix where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target]
lean_lib IxDE where
  srcDir := "IxDE"
  roots := #[`IxDE.PreIxon, `IxDE.Store.Core, `IxDE.IxNS]
  globs := #[
    .andSubmodules `IxDE.PreIxon,
    .one `IxDE.Store.Core,
    .andSubmodules `IxDE.IxNS
  ]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.IxNSTest]

@[default_target]
lean_exe «ixde-ixns-test» where
  srcDir := "IxDE"
  root := `IxDETests.IxNSTest

@[default_target]
lean_exe «ixde-notary» where
  srcDir := "IxDE"
  root := `IxDE.IxNS.NotaryMain
