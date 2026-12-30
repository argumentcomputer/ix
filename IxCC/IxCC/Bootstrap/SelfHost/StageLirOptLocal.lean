import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.LirOptClean
import IxCC.Lir.Gc

/-!
# Self-Hosted Compiler Stage: Validated Local LIR SSA Optimization (`LowerOut` → `LowerOut`)

100% pure, single-threaded (zero `Task.spawn`), zero-`Std.Format`/`repr` stage running the
full validated intra-procedural local LIR SSA pipeline matching `IxCC.Lir.Opt.runLocal`:
- `LirOptClean.runLocal`: per-function `localOptPair` (`optimizeFuncWithPlan` =
  `gvnFunc` → `licmFunc` → `hoistInvariantLoadsFunc` → `gvnFunc` → `hoistLargeConstsFunc`,
  with `repairFullWithPlan`, `licmPureFunc`, GVN-only, and `pruneFuncWithPlan` fallbacks),
  strictly validated by `checkFuncWithPlan` + `Func.checkShape` + `Func.checkSsa`
  for all non-trivial functions within `maxLocalOptBlocks`
- `LirOptClean.mergeJumpPassLoop`: validated forward jump-block coalescing
- `LirOptClean.runCompactAt`: validated VReg compaction for functions with `defBound > 2048`
- `IxCC.Lir.Gc.compactExports` + `Lir.Gc.remapEnv` / `Lir.Gc.remapReps` across `gcMap`
- Fail-closed `IxCC.Lir.Program.check` gate at output boundary

Honors `flags` bit `0x20` (`--no-opt`): short-circuits cleanly when set while keeping the
returned `ByteArray` statically `.packed .w8` (`0x7F02`) via `encodeLowerOut` / `encodeError`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace IxCC.Bootstrap.SelfHost.StageLirOptLocal

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LirCodec
open IxCC.Bootstrap.SelfHost.LirOptClean

private def countBlocks (p : IxCC.Lir.Program) : Nat :=
  p.funcs.foldl (init := 0) fun acc fn => acc + fn.blocks.size

private def compactAllVRegs (p : IxCC.Lir.Program) : IxCC.Lir.Program :=
  (List.range p.funcs.size).foldl runCompactAt p

private def remapAfterGc (inp : LowerOut) (optLir : IxCC.Lir.Program) :
    Except String LowerOut :=
  let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports optLir
  if !checkProgramClean compactLir then
    .error "lir-opt-local: program check failed"
  else
    let nFuncs := compactLir.funcs.size
    let defaultClobbers : List IxCC.X86.GPR := IxCC.X86.SysV.callerSaved.toList
    let remappedClobbers :=
      IxCC.Lir.Gc.remapEnv gcMap defaultClobbers fun fi =>
        inp.envClobbers[fi]?.getD defaultClobbers
    let remappedReps :=
      IxCC.Lir.Gc.remapReps gcMap fun fi =>
        (inp.reps[fi]?).join
    let envClobbers := (Array.range nFuncs).map remappedClobbers
    let reps := (Array.range nFuncs).map remappedReps
    .ok { inp with lir := compactLir, envClobbers, reps }

private def handleLirOptLocal (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    if (inp.flags &&& 0x20) != 0 then
      let payload := encodeLowerOut inp
      .ok (s!"lir-opt-local: skipped (--no-opt) funcs={inp.lir.funcs.size} wire={payload.size}B",
           payload)
    else
      let preFuncs := inp.lir.funcs.size
      let preBlks := countBlocks inp.lir
      let p1 := runLocal inp.lir
      let p2 := mergeJumpOnlyPassLoop mergeJumpPassFuel .leaf p1
      let p3 := compactAllVRegs p2
      match remapAfterGc inp p3 with
      | .error e => .error (1, e)
      | .ok out =>
        let postFuncs := out.lir.funcs.size
        let postBlks := countBlocks out.lir
        let payload := encodeLowerOut out
        .ok (s!"lir-opt-local: funcs={preFuncs}->{postFuncs} blocks={preBlks}->{postBlks} wire={payload.size}B",
             payload)

def stageLirOptLocalRun (req : ByteArray) : ByteArray :=
  match handleLirOptLocal req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageLirOptLocal
