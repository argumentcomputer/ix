module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ProofBlank
public import IxCK.ConIx.ProofBlankHExpr
public import IxCK.ConIx.NbECache
public import IxCK.ConIx.NbERed
public import IxCK.ConIx.NbE
public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Machine
public import IxCK.ConIx.LazySpine
public import IxCK.ConIx.Fast
public import IxCK.ConIx.Order
public import IxCK.ConIx.TaskOrder
public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.ConIx.Ingress.AnonIxe
public import IxCK.ConIx.Ingress.Export
public import IxCK.ConIx.Ingress.Olean
public import IxCK.ConIx.Fallback
public import IxCK.ConIx.CfkFast
public import IxCK.ConIx.ABI

/-!
# `IxCK.ConIx` — Pure Total `IxCC`-Compilable `ConIx-KHM` Core Engine, Dual Ingress & 7-Root ABI (`Ix 0.6.0`)

Root aggregator re-exporting Track 1's 6 core modules + Track 2's 6 ingress/scheduler/fallback/ABI modules:
1. `IxCK.ConIx.Table` — fixed-capacity epoch-stamped `EpochMap32` / `EpochMap64` (`O(1)` reset)
2. `IxCK.ConIx.Arena` — two-tier `.packed .w32` SoA handle arena (`PhaseA` + `PhaseB` bump)
3. `IxCK.ConIx.Mask` — 64-bit split loose-`BVar` support masks & per-constant `npMask` / `blankHandle = 1`
4. `IxCK.ConIx.ScopedFVar` — scoped canonical `fvar` reuse table & renaming-invariance hooks
5. `IxCK.ConIx.Machine` — L2-resident `WmArea` Krivine Head Machine (`wmRun`, `wmBeta`, `wmZeta`, `wmDelta`, `wmNatLit`, `wmProj`, `wmIota`)
6. `IxCK.ConIx.Fast` — accept-only lazy-spine `inferKhm` + masked `defEqKhm` (`1` = `ACCEPT`, `0` = `FALLBACK`)
7. `IxCK.ConIx.Order` — 3-pass 11-bit radix namespace scheduler (`32`-decl chunks, monotone `taskDeclLimit`)
8. `IxCK.ConIx.Ingress.IxeV6` — pure total `.ixe` v6 `soa_radix` + `RoleTableV6` (`0xE8 0C`) reader with lazy `.thm` proof slices
9. `IxCK.ConIx.Ingress.Export` — fast verified `lean4export` `3.1.0`/`3.2.0` NDJSON reader (byte templates + JSON fallback + lazy `ProofExportTable`)
10. `IxCK.ConIx.Ingress.Olean` — pure-Lean bounds-checked `.olean` `v1`–`v4` multi-module region reader with lazy `.thm` proof pointers
11. `IxCK.ConIx.Fallback` — accept-only per-decl fallback bridge via `ConIxArena.toHExpr` to verified `IxCK.Kernel.Checker.Native`
12. `IxCK.ConIx.ABI` — 7-root placed `ConIxABI` (`conix_env_empty` .. `conix_env_task_count`) & `conIxIngressSelfTest`
-/
