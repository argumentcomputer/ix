import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.AnfCodec
import IxOS.SelfHost.FirCodec
import IxCC.Fir.Lower
import IxCC.Own.Plain.ArrLitFuse
import IxCC.Own.Plain.AlphaRename

/-!
# Self-Hosted Compiler Stage: ANF → FIR Lowering (`AnfOut` → `FirOut`)

Runs ONLY `IxCC.Fir.lowerArr` (first-order ANF to FIR).
Zero `Anf.Walk`, zero `Anf.Shrink`, zero `Anf.Inline`, zero `Anf.Specialize`, zero `Anf.Defun`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageFirLower

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.AnfCodec
open IxOS.SelfHost.FirCodec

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
      let fir := IxCC.Own.Plain.AlphaRename.run (IxCC.Own.Plain.ArrLitFuse.run rawFir)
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
          fir }
      let payload := encodeFirOut out
      .ok (s!"firLower: firFuns={fir.size} wire={payload.size}B", payload)

def stageFirLowerRun (req : ByteArray) : ByteArray :=
  match handleFirLower req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageFirLower