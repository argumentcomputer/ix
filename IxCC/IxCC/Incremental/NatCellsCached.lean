import IxCC.Recheck.NatCells
import IxCC.Incremental.Driver

/-!
# Producer-Only Cached `NatCells` Compilation (`IxCC.Incremental.NatCellsCached`)

Strictly producer-only wrapper around `IxCC.Recheck.NatCells` + `IxCC.Incremental.Driver`.
Separated from `IxCC.Recheck.NatCells` so `Recheck.NatCells`, `Recheck.Rc.*`,
`Exe.Cert.*`, `Compile.CellsDirect`, and `verify-exe` have **zero transitive import** of
`IxCC.Incremental.*` (or any disk-cache `IO.FS` / `IO.asTask` modules).
-/

set_option autoImplicit false

namespace IxCC.Incremental.NatCellsCached

open IxCC.Recheck
open IxCC.Recheck.NatCells

/-- Incremental producer-cached variant of `Recheck.NatCells.produceObject`: runs the exact same
parallel front end (`cellsFrontPar`), `Box`, parallel plain-RC ownership (`lowerCellsFromFrontPar`),
and lowering as `produceObject`, then accelerates per-function `Lir.Opt` and back-end
(`Select` + `Alloc` + `Stacking` + `Backend.layPar` + `Backend.finishPar`) via the authenticated
content-addressed `B2M16` disk cache (`IxCC.Incremental.Driver.finishLoweredCached`). Produces
100% bit-for-bit identical `.o` bytes to `produceObject` across cold, warm, and incrementally
edited builds for every `workers`.

**Producer-only:** never imported or invoked on any verification or certificate-replay path. -/
def produceObjectCached (cfg : Config) (inp : Recheck.Input)
    (cache? : Option Incremental.Store.CacheConfig)
    (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    ExceptT Err IO (Recheck.NatCells.Produced × Incremental.Store.CacheStats) := do
  let tFront0 ← IO.monoMsNow
  let (cfg', front, candidate, lowered) ← ExceptT.mk (IO.lazyPure fun _ => do
    let (lib, cfg', front) ← cellsFrontPar workers cfg inp
    let (front, candidate, lowered) ← lowerCellsFromFrontPar workers cfg' lib front packedExports
    pure (cfg', front, candidate, lowered))
  let frontMs := (← IO.monoMsNow) - tFront0
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rawEnv : Xv.Xl.Env := { layout.arrEnv cfg'.env with allowRbp := cfg'.env.allowRbp }
  let provenance := cfg'.provenance.getD
    (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
  let flags : Incremental.Key.CompileFlags :=
    { isa := cfg'.isa
      opt := true
      allowRbp := cfg'.env.allowRbp
      packedExports
      natCells := true
      relaxShort := true
      alignLoops := true
      externsEnabled := !externTable.isEmpty
      copyGateHash := Incremental.Key.copyGateHash cfg'.copyGate
      denyHash := Incremental.Key.defaultDenyHash
      passParams := {} }
  let (backend, stats) ← ExceptT.mk <|
    Incremental.Driver.finishLoweredCached cache? flags workers cfg'.isa rawEnv lowered
      (cellsReps lowered) provenance externTable front.src front.fir addrNames frontMs
  let rows := (List.range front.src.roots.length).zip
    (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
  let prod : Recheck.NatCells.Produced :=
    { backend, src := front.src, roots := Recheck.rootsOf cfg' front.src candidate.base lowered.runtime rows }
  pure (prod, stats)

end IxCC.Incremental.NatCellsCached
