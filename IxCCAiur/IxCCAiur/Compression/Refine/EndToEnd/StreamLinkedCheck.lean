import IxCCAiur.Compression.Refine.EndToEnd.StreamBitVecCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecs
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashCallerCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamStringCheck
import IxCCAiur.ScalarGuard

/-! Check the complete pinned binding set on the driver's own linked program.
The stage witnesses and wrapper checks all use the same pre-fusion functions. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Lower (funName)
open StructuredEntry (functionsOnly)
open StreamElimStageB (computeStageABWitnesses)

def pinnedIds : List IxCC.Fir.FunId :=
  [12, 13, 17, 50, 107, 120, 123, 124, 187, 242, 245, 246, 424, 425, 686, 687,
   800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 900, 902]

def checkLinked (l : Driver.TypedLinked) : Bool :=
  let P := functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  l.boundFunIds == pinnedIds &&
  ScalarEncoder.checkPins P CodecCheck.cf CodecCheck.ct &&
  BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions &&
  ScalarGuard.checkProgram P 900 CodecCheck.ct.key &&
  match l.loweredRaw?, l.loweredPreFuse?, l.paramsDesc? with
  | some lp, some run, some desc =>
    let fns := run.program.functions
    let s := l.prepared.environment.source
    let d := desc.byteListDesc
    let w := computeStageABWitnesses s lp fns d (l.boundFunIds.map funName)
    (l.boundFunIds.all fun g => lp.program.functions.any (fun f => f.name == funName g)) &&
    (w.2.2.2.2.1.any fun spec => StreamHashWords.check P cert plan d spec 13 StreamHashWords.pinned) &&
    CodecCheck.checkAll P cert plan d w.2.2.2.2.2 &&
    StringCheck.checkSource s [l.entry] P cert plan fns &&
    IntCheck.check P cert plan fns &&
    BitVecCheck.check774 P cert plan fns && BitVecCheck.check775 P cert plan fns &&
    ByteCheck.check P cert plan fns 12 && ByteCheck.check P cert plan fns 187 &&
    HashCallerCheck.check P cert plan fns 123 && HashCallerCheck.check P cert plan fns 124
  | _, _, _ => false

end IxCC.AiurBackend.StreamBindings
