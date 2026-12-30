import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Fir.Lower

/-!
# Self-Hosted Compiler Stage: ANF → FIR Lowering (`AnfOut` → `FirOut`)

Runs ONLY `IxCC.Fir.lowerArr` (first-order ANF to raw FIR; certified 17-pass FIR optimization
runs in `StageFirOpt`).
Zero `Anf.Walk`, zero `Anf.Shrink`, zero `Anf.Inline`, zero `Anf.Specialize`, zero `Anf.Defun`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageFirLower

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.AnfCodec
open IxCC.Bootstrap.SelfHost.FirCodec

private def handleFirLower (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeAnfOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    match IxCC.Fir.lowerArr inp.anf with
    | .error (.closures fns apps globs) =>
      .error (1, s!"fir: residual closures (fns={fns.length}, apps={apps.length}, globs={globs.length})")
    | .error (.malformed g what) => .error (1, s!"fir: global {g}: {what}")
    | .error (.missing g) => .error (1, s!"fir: missing global {g}")
    | .error .pins => .error (1, "fir: missing pinned Nat/Bool constructors")
    | .error (.arrays what) => .error (1, s!"fir: arrays: {what}")
    | .ok rawFir =>
      let out : FirOut :=
        { cmd := inp.cmd
          flags := inp.flags
          packTail := inp.packTail
          rootAddr := inp.rootAddr
          reachedCount := inp.reachedCount
          names := inp.names
          nUser := inp.nUser
          natEntries := inp.natEntries
          natDiags := inp.natDiags
          fir := rawFir }
      let payload := encodeFirOut out
      .ok (s!"firLower: firFuns={rawFir.size} wire={payload.size}B", payload)

def stageFirLowerRun (req : ByteArray) : ByteArray :=
  match handleFirLower req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageFirLower