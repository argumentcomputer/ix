import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.XvCodec
import IxCC.Bootstrap.SelfHost.XlCodec
import IxCC.Bootstrap.SelfHost.AllocClean
import IxCC.Bootstrap.SelfHost.ValidateClean
import IxCC.Xv.Alloc.Apply

/-!
# Self-Hosted Compiler Stage: Validated Register Allocation (`XvOut` → `XlOut`)

Single-threaded (zero `Task.spawn`), zero-`ReaderT`/zero-`StateT` mirror of
`IxCC.Xv.Alloc.allocFunc` cascade, with every single function validated by
`IxCC.Xv.Validate.func env fi f o`:
1. Chaitin-Briggs / Iterated Register Coalescing (`AllocClean.graphColorRun`)
2. SSA Linear Scan fallback (`AllocClean.linearScanRun`)
3. All-Slots fallback of last resort (`AllocClean.allSlotsRun`, with valid certificates)

Applies validated outputs via `IxCC.Xv.Alloc.applyProgram` and reports per-tier counts
(`irc`, `scan`, `slots`) in the stage status message.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageRegAlloc

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.XvCodec
open IxCC.Bootstrap.SelfHost.XlCodec
open IxCC.Xv
open IxCC.Xv.Alloc

private inductive Tier where
  | irc
  | scan
  | slots

private def tryAllSlots (env : Xl.Env) (fi : Nat) (f : Func IxCC.Lir.VReg) :
    Except String (Output × Tier) :=
  match IxCC.Bootstrap.SelfHost.AllocClean.allSlotsRun env f with
  | .error e => .error s!"regalloc f{fi}: all slots failed: {e}"
  | .ok o =>
    match IxCC.Bootstrap.SelfHost.ValidateClean.func env fi f o with
    | .ok () => .ok (o, .slots)
    | .error e => .error s!"regalloc f{fi}: all slots rejected: {e.text}"

private def tryLinearScan (env : Xl.Env) (fi : Nat) (f : Func IxCC.Lir.VReg) :
    Except String (Output × Tier) :=
  match IxCC.Bootstrap.SelfHost.AllocClean.linearScanRun env f with
  | .error _ => tryAllSlots env fi f
  | .ok o =>
    match IxCC.Bootstrap.SelfHost.ValidateClean.func env fi f o with
    | .ok () => .ok (o, .scan)
    | .error _ => tryAllSlots env fi f

private def allocOneFunc (env : Xl.Env) (fi : Nat) (f : Func IxCC.Lir.VReg) :
    Except String (Output × Tier) :=
  match IxCC.Bootstrap.SelfHost.AllocClean.graphColorRun env f with
  | .error _ => tryLinearScan env fi f
  | .ok o =>
    match IxCC.Bootstrap.SelfHost.ValidateClean.func env fi f o with
    | .ok () => .ok (o, .irc)
    | .error _ => tryLinearScan env fi f

private def allocFuncsLoop (env : Xl.Env) (funcs : Array (Func IxCC.Lir.VReg)) :
    Nat → Nat → List Output → Nat → Nat → Nat →
    Except String (List Output × Nat × Nat × Nat)
  | 0, _, acc, irc, scan, slots => .ok (acc.reverse, irc, scan, slots)
  | fuel + 1, fi, acc, irc, scan, slots =>
    if h : fi < funcs.size then
      match allocOneFunc env fi funcs[fi] with
      | .error e => .error e
      | .ok (o, tier) =>
        let (irc', scan', slots') := match tier with
          | .irc => (irc + 1, scan, slots)
          | .scan => (irc, scan + 1, slots)
          | .slots => (irc, scan, slots + 1)
        allocFuncsLoop env funcs fuel (fi + 1) (o :: acc) irc' scan' slots'
    else .ok (acc.reverse, irc, scan, slots)

private def handleRegAlloc (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeXvOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let defaultClob := IxCC.X86.SysV.callerSaved.toList
    let env : Xl.Env :=
      { clobbers := fun f => (inp.envClobbers[f]?).getD defaultClob
        allowRbp := inp.envAllowRbp }
    let n := inp.xv.funcs.size
    match allocFuncsLoop env inp.xv.funcs n 0 [] 0 0 0 with
    | .error e => .error (1, e)
    | .ok (outs, irc, scan, slots) =>
      match applyProgram inp.xv outs with
      | .error e => .error (1, s!"regalloc apply: {e}")
      | .ok xl =>
        let out : XlOut :=
          { cmd := inp.cmd
            flags := inp.flags
            packTail := inp.packTail
            rootAddr := inp.rootAddr
            reachedCount := inp.reachedCount
            useCells := inp.useCells
            xl
            envAllowRbp := inp.envAllowRbp
            envClobbers := inp.envClobbers
            reps := inp.reps }
        let payload := encodeXlOut out
        .ok (s!"regalloc: xlFuncs={xl.funcs.size} irc={irc} scan={scan} slots={slots} allowRbp={inp.envAllowRbp} wire={payload.size}B", payload)

def stageRegAllocRun (req : ByteArray) : ByteArray :=
  match handleRegAlloc req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

private theorem _realizeEqDefs : True := by
  have _ := @allocFuncsLoop.eq_def
  trivial

end IxCC.Bootstrap.SelfHost.StageRegAlloc
