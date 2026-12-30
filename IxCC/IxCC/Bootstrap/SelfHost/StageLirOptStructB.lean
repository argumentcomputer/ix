import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.LirOptClean
import IxCC.Lir.Gc

/-!
# Self-Hosted Compiler Stage: Validated Structural LIR SSA Optimization B (`LowerOut` → `LowerOut`)

100% pure, single-threaded (zero `Task.spawn`), zero-`Std.Format`/`repr` stage running the
second half of `IxCC.Lir.Opt.Driver.run`'s validated structural passes (steps 11–13) in exact
schedule order:
1. `unrollLoop`: bounded 2×–4× hot scalar loop unrolling
2. `sinkLoadPassLoop`: dead-load sinking
3. `loopStages`: validated `runLoopVersion` (`TagUnswitch` + `GuardPeel` + `DynLoopVersion`)
   followed by `mergeJumpPassLoop` on changed functions
4. `postLoopStages (sameFuncs p8 p9)`: `stripMine4Program`, `unrollLoop postUnrollFuel`,
   validated `runStripMine` (`TagUnswitch.stripMine4Func`), and final `mergeJumpPassLoop`
5. `IxCC.Lir.Gc.compactExports` + `Lir.Gc.remapEnv` / `Lir.Gc.remapReps` across `gcMap`
6. Fail-closed `checkProgramClean` (exact `IxCC.Lir.Program.check` mirror) gate at output boundary

Composes sequentially after `StageLirOptStructA` (steps 2–10) and between `StageLirOptLocal`
passes (`StageRtLir → StageLirOptLocal → StageLirOptStructA → StageLirOptStructB →
StageLirOptLocal → StageSelect`).

Honors `flags` bit `0x20` (`--no-opt`): short-circuits cleanly when set while keeping the
returned `ByteArray` statically `.packed .w8` (`0x7F02`) via `encodeLowerOut` / `encodeError`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace IxCC.Bootstrap.SelfHost.StageLirOptStructB

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LirCodec
open IxCC.Bootstrap.SelfHost.LirOptClean

private def countBlocks (p : IxCC.Lir.Program) : Nat :=
  p.funcs.foldl (init := 0) fun acc fn => acc + fn.blocks.size

private def remapAfterGc (inp : LowerOut) (optLir : IxCC.Lir.Program) :
    Except String LowerOut :=
  let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports optLir
  if !checkProgramClean compactLir then
    .error "lir-opt-struct-b: program check failed"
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

private def handleLirOptStructB (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    if (inp.flags &&& 0x20) != 0 then
      let payload := encodeLowerOut inp
      .ok (s!"lir-opt-struct-b: skipped (--no-opt) funcs={inp.lir.funcs.size} wire={payload.size}B",
           payload)
    else
      let p6 := inp.lir
      let preFuncs := p6.funcs.size
      let preBlks := countBlocks p6
      let p7  := unrollLoopFast unrollFuel .leaf p6
      let p8  := sinkLoadPassLoopFast sinkLoadPassFuel .leaf p7
      let p9  := loopStagesFast p8
      let p10 := postLoopStagesFast (sameFuncs p8 p9) p9
      match remapAfterGc inp p10 with
      | .error e => .error (1, e)
      | .ok out =>
        let postFuncs := out.lir.funcs.size
        let postBlks := countBlocks out.lir
        let payload := encodeLowerOut out
        .ok (s!"lir-opt-struct-b: funcs={preFuncs}->{postFuncs} blocks={preBlks}->{postBlks} wire={payload.size}B",
             payload)

def stageLirOptStructBRun (req : ByteArray) : ByteArray :=
  match handleLirOptStructB req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageLirOptStructB
