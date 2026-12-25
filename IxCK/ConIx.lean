module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Machine
public import IxCK.ConIx.Fast

/-!
# `IxCK.ConIx` — Pure Total `IxCC`-Compilable `ConIx-KHM` Core Engine (`Ix 0.6.0`)

Root aggregator re-exporting Track 1's 6 core modules:
1. `IxCK.ConIx.Table` — fixed-capacity epoch-stamped `EpochMap32` / `EpochMap64` (`O(1)` reset)
2. `IxCK.ConIx.Arena` — two-tier `.packed .w32` SoA handle arena (`PhaseA` + `PhaseB` bump)
3. `IxCK.ConIx.Mask` — 64-bit split loose-`BVar` support masks & per-constant `npMask` / `blankHandle = 1`
4. `IxCK.ConIx.ScopedFVar` — scoped canonical `fvar` reuse table & renaming-invariance hooks
5. `IxCK.ConIx.Machine` — L2-resident `WmArea` Krivine Head Machine (`wmRun`, `wmBeta`, `wmZeta`, `wmDelta`, `wmNatLit`, `wmProj`, `wmIota`)
6. `IxCK.ConIx.Fast` — accept-only lazy-spine `inferKhm` + masked `defEqKhm` (`1` = `ACCEPT`, `0` = `FALLBACK`)
-/
