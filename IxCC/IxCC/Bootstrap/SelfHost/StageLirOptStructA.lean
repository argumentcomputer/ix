import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.LirOptClean
import IxCC.Lir.Gc

/-!
# Self-Hosted Compiler Stage: Validated Structural LIR SSA Optimization A (`LowerOut` → `LowerOut`)

100% pure, single-threaded (zero `Task.spawn`), zero-`Std.Format`/`repr` stage running the
first half of `IxCC.Lir.Opt.Driver.run`'s validated structural passes (steps 2–10) in exact
schedule order:
1. `slowExitPass`: split slow exits of tagged primitives so fast paths fold
2. `mergeJumpPassLoop`: forward jump-block coalescing
3. `versionOddFuncLoop`: odd-fixnum entry function versioning
4. `inlineTailLoop`: bounded non-recursive `.tail` helper inlining
5. `inlineHelpersLoop`: bounded non-recursive helper call inlining
6. `tailLoopPass`: self tail calls as loops over a copy of function body
7. `versionOddLoop`: multi-operand odd-fixnum natural-loop versioning
8. `ifConvLoop`: branchless diamond if-conversion (+ `runCompactAt`)
9. `inlineSelfLoop`: bounded self-recursive peeling (+ `slowExitStep`)
10. `IxCC.Lir.Gc.compactExports` + `Lir.Gc.remapEnv` / `Lir.Gc.remapReps` across `gcMap`
11. Fail-closed `checkProgramClean` (exact `IxCC.Lir.Program.check` mirror) gate at output boundary

Composes sequentially with `StageLirOptStructB` (steps 11–13: unrolling, dead-load sinking,
validated loop versioning / tag unswitching / guard peeling, and 4× strip-mining) to achieve
full validated structural parity with `IxCC.Lir.Opt.Driver.run`.

Note: `Lir.Opt.Trmc.trmcProgram` is intentionally excluded, matching `IxCC.Lir.Opt.Driver.run`
(where TRMC is kept separate because `trmcProgram_sim` requires the non-syntactic dynamic heap
obligation `Trmc.ProgramHoleIsolated`).

Honors `flags` bit `0x20` (`--no-opt`): short-circuits cleanly when set while keeping the
returned `ByteArray` statically `.packed .w8` (`0x7F02`) via `encodeLowerOut` / `encodeError`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace IxCC.Bootstrap.SelfHost.StageLirOptStructA

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LirCodec
open IxCC.Bootstrap.SelfHost.LirOptClean

private def countBlocks (p : IxCC.Lir.Program) : Nat :=
  p.funcs.foldl (init := 0) fun acc fn => acc + fn.blocks.size

private def remapAfterGc (inp : LowerOut) (optLir : IxCC.Lir.Program) :
    Except String LowerOut :=
  let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports optLir
  if !checkProgramClean compactLir then
    .error "lir-opt-struct-a: program check failed"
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

private def handleLirOptStructA1 (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    if (inp.flags &&& 0x20) != 0 then
      let payload := encodeLowerOut inp
      .ok (s!"lir-opt-struct-a1: skipped (--no-opt) funcs={inp.lir.funcs.size} wire={payload.size}B",
           payload)
    else
      let p0 := inp.lir
      let preFuncs := p0.funcs.size
      let preBlks := countBlocks p0
      let p1s := slowExitPassFast (List.range p0.funcs.size) p0
      let p1m := mergeJumpPassLoopFast mergeJumpPassFuel .leaf p1s
      let p1v := versionOddFuncLoopFast versionOddFuncFuel .leaf p1m
      let p2  := inlineTailLoopFast .leaf tailInlineFuel .leaf p1v
      let p3  := inlineHelpersLoopFast .leaf helperInlineFuel .leaf p2
      let out : LowerOut := { inp with lir := p3 }
      let postFuncs := out.lir.funcs.size
      let postBlks := countBlocks out.lir
      let payload := encodeLowerOut out
      .ok (s!"lir-opt-struct-a1: funcs={preFuncs}->{postFuncs} blocks={preBlks}->{postBlks} wire={payload.size}B",
           payload)

private def handleLirOptStructA2 (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    if (inp.flags &&& 0x20) != 0 then
      let payload := encodeLowerOut inp
      .ok (s!"lir-opt-struct-a2: skipped (--no-opt) funcs={inp.lir.funcs.size} wire={payload.size}B",
           payload)
    else
      let p3 := inp.lir
      let preFuncs := p3.funcs.size
      let preBlks := countBlocks p3
      let p3t := tailLoopPassFast (List.range p3.funcs.size) p3
      let p4  := versionOddLoopFast versionOddFuel .leaf p3t
      let p5  := ifConvLoopFast ifConvFuel .leaf p4
      let p6  := inlineSelfLoopFast selfInlineFuel .leaf .leaf p5
      match remapAfterGc inp p6 with
      | .error e => .error (1, e)
      | .ok out =>
        let postFuncs := out.lir.funcs.size
        let postBlks := countBlocks out.lir
        let payload := encodeLowerOut out
        .ok (s!"lir-opt-struct-a2: funcs={preFuncs}->{postFuncs} blocks={preBlks}->{postBlks} wire={payload.size}B",
             payload)

def stageLirOptStructA1Run (req : ByteArray) : ByteArray :=
  match handleLirOptStructA1 req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

def stageLirOptStructA2Run (req : ByteArray) : ByteArray :=
  match handleLirOptStructA2 req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageLirOptStructA
