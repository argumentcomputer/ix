import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.LirCodec
import IxOS.SelfHost.XlCodec
import IxOS.SelfHost.SelectClean
import IxOS.SelfHost.AllSlotsClean

/-!
# Self-Hosted Compiler Stage 7: Instruction Selection + Register Allocation (`Lir` → `Xl`)

100% pure, first-order, ZERO-`NatLib`, ZERO-`StateT`, ZERO-`X86.Table`, ZERO-`ElfPack`
instruction selection (`SelectClean`) and all-slots register allocation (`AllSlotsClean`).
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageSelectAlloc

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.LirCodec
open IxOS.SelfHost.XlCodec

private def handleSelectAlloc (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    match IxOS.SelfHost.SelectClean.selectBase inp.lir with
    | .error e => .error (1, e)
    | .ok xv =>
      match IxOS.SelfHost.AllSlotsClean.allocProgram xv with
      | .error e => .error (1, e)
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
        .ok (s!"select+alloc: xlFuncs={xl.funcs.size} wire={payload.size}B", payload)

def stageSelectAllocRun (req : ByteArray) : ByteArray :=
  match handleSelectAlloc req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageSelectAlloc
