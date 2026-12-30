import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.CfgRawCodec
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.WordDefs
import IxCC.Cfg.Rc.PtrEq

/-!
# Self-Hosted Compiler Stage: Certified `PtrEq` Reflexive Equality Plan (`CfgRawOut` → `CfgRawOut`)

Dedicated pure stage computing `IxCC.Cfg.Rc.PtrEq.buildPlan` cleanly decoupled from
`StageArrConsume` (zero `ArrayNative.consumeAll`, zero `Fir.Descent`, zero `NatCells`
refusal gates, zero `CfgCodec`), keeping both stages comfortably within `Anf.backWork` budgets.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StagePtrEq

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.CfgRawCodec

private def handlePtrEq (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeCfgRawOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := inp.fir
    let P := inp.rcProg
    let useCells := inp.useCells
    let arrL := inp.arrL
    let l : IxCC.Cfg.Rc.Native.Layout :=
      ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
    let W := if useCells then IxCC.Cfg.Rc.WordDefs.checkedWordDefs P.base l arrL else {}
    let effL := if useCells then IxCC.Cfg.Rc.NatCells.cellsLayout W arrL else arrL
    let isLib : IxCC.Fir.FunId → Bool :=
      if useCells then
        let entries := IxCC.Rt.NatCells.natPrims.filterMap fun op => inp.slowEntries.lookup op
        (IxCC.Cfg.Rc.NatCells.reachFrom fir entries).contains
      else fun _ => false
    let retWord : IxCC.Fir.FunId → Bool := if useCells then W.ret else fun _ => false
    let ptrPlan := IxCC.Cfg.Rc.PtrEq.buildPlan fir effL inp.borrows isLib retWord
    let out : CfgRawOut := { inp with ptrPlan }
    let payload := encodeCfgRawOut out
    .ok (s!"ptrEq: entries={ptrPlan.length} cells={useCells} wire={payload.size}B", payload)

def stagePtrEqRun (req : ByteArray) : ByteArray :=
  match handlePtrEq req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StagePtrEq
