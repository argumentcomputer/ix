import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Own.Plain.FirOpt

/-!
# Self-Hosted Compiler Stage: Certified 17-Pass FIR Optimization (`FirOut` → `FirOut`)

Runs the full certified `IxCC.Own.Plain.FirOpt.runRaw {}` pipeline on raw `Fir.Program`:
`Sink` → `CafHoist` → `TailAssoc` → `UnboxProd` → `ArityRaise` → `SmallInline` → `CtorFold` →
`UnboxReturn` → `SpecInline` → `ProjHoist` → `CtorFold` → `UnboxProd.step` → `CtorFold` →
`Sink` → `LoopUnroll` → `ArrLitFuse` → `NatDemand` → `PreLoopAlias` → `WordToNatFuse` →
`UntailBorrow` → `AlphaRename`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageFirOpt

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.FirCodec

private def handleFirOpt (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeFirOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := IxCC.Own.Plain.FirOpt.runRaw .leaf inp.fir
    let out : FirOut := { inp with fir }
    let payload := encodeFirOut out
    .ok (s!"firOpt: firFuns={fir.size} wire={payload.size}B", payload)

def stageFirOptRun (req : ByteArray) : ByteArray :=
  match handleFirOpt req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageFirOpt
