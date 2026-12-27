import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.ShapeCodec
import IxOS.SelfHost.CfgRawCodec
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Owned
import IxCC.Cfg.Rc.Lower
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.DropUniq
import IxCC.Anf.Budget

/-!
# Self-Hosted Compiler Stage: Ownership Planning & Scoped RC CFG (`BoxedShapeOut` → `CfgRawOut`)

100% `ShapeInfer`-free, `NatCells.Box`-free, `Certificate`-free, `ArrayNative`-free stage:
- `Own.Plain.Live.liveMap` + `Own.Plain.checkOwnedJ`
- `Cfg.Rc.generate` + `noNatCtor` + `programNames` + `sourceDense` + `DropUniq.collectAll`
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageOwnPlan

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.ShapeCodec
open IxOS.SelfHost.CfgRawCodec

private def totalParams (F : IxCC.Fir.Program) : Nat :=
  F.funList.foldl (fun n (_, fd) => n + fd.params.length) 0

private def handleOwnPlan (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeBoxedShapeOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := inp.fir
    let useCells := inp.useCells
    if totalParams fir > IxCC.Anf.maxParamTotal then
      .error (1, "own: total parameter count exceeds budget")
    else
      let bodies := IxCC.Own.Plain.Live.liveMap fir useCells
      let sigs := IxCC.Own.Plain.ownSigs fir bodies .leaf .leaf useCells
      if !IxCC.Own.Plain.checkOwnedJ fir bodies .leaf .leaf useCells sigs then
        .error (1, "own: liveMap ownership check failed")
      else if useCells && !IxCC.Cfg.Rc.noNatCtor fir bodies then
        .error (1, "unchecked RC Cfg candidate")
      else if !IxCC.Cfg.Rc.programNames fir bodies || !IxCC.Cfg.Rc.sourceDense fir then
        .error (1, "unchecked RC Cfg candidate")
      else match IxCC.Cfg.Rc.generate fir bodies with
        | none => .error (1, "rc.cfg: ownership candidate lowering declined")
        | some rcProg =>
          let uniqSets := IxCC.Cfg.Rc.DropUniq.collectAll fir bodies .leaf .leaf sigs
          let out : CfgRawOut :=
            { cmd := inp.cmd
              flags := inp.flags
              packTail := inp.packTail
              rootAddr := inp.rootAddr
              reachedCount := inp.reachedCount
              names := inp.names
              useCells
              fir
              slowEntries := inp.slowEntries
              arrL := inp.arrL
              rcProg
              uniqSets }
          let payload := encodeCfgRawOut out
          .ok (s!"ownPlan: funs={rcProg.base.size} cells={useCells} wire={payload.size}B", payload)

def stageOwnPlanRun (req : ByteArray) : ByteArray :=
  match handleOwnPlan req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageOwnPlan
