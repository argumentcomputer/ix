import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.ShapeCodec
import IxCC.Bootstrap.SelfHost.CfgRawCodec
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Owned
import IxCC.Cfg.Rc.Lower
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.DropUniq
import IxCC.Anf.Budget

/-!
# Self-Hosted Compiler Stage: FBIP Ownership Planning (`BoxedShapeOut` → `CfgRawOut`)

Primary ownership stage running unified dynamic-mode FBIP ownership placement
(`liveMapCellsFull` when `useCells = true`, `liveMapFull` when `useCells = false && !hasArrPrim`):
- Interprocedural `@borrowed` (`inferBorrowsWith F true useCells`)
- Interprocedural + join-point `@unique` (`inferUniqs`)
- FBIP `reset`/`reuse` (`liveBodyFull`, respecting `noReset` raw registers)
- Validated fail-closed via `Own.Plain.ownSigs`, `Own.Plain.checkOwnedJ`, `Cfg.Rc.noNatCtor`,
  `Cfg.Rc.programNames`, `Cfg.Rc.sourceDense`, and `Cfg.Rc.generate` (all constituents of
  `Cfg.Rc.checkScopedProgramN`), feeding real `borrows`/`uniqs` into `DropUniq.collectAll`.
- When declined (or when `!useCells && hasArrPrim`), returns status `3` so the CLI invokes
  `StageOwnPlanArr` for the full array/borrow/liveness fallback cascade (`liveMapArrCells` /
  `liveMapArr` → `liveMapWithArrCells` / `liveMapWithArr` → `liveBodyWith` → `liveMap`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageOwnPlan

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.ShapeCodec
open IxCC.Bootstrap.SelfHost.CfgRawCodec

private def totalParams (F : IxCC.Fir.Program) : Nat :=
  F.funList.foldl (fun n (_, fd) => n + fd.params.length) 0

private def rhsIsArrPrim : IxCC.Fir.Rhs → Bool
  | .prim (.arr _) _ => true
  | _ => false

mutual
private def codeHasArrPrim : IxCC.Fir.Code → Bool
  | .bind _ rhs k => rhsIsArrPrim rhs || codeHasArrPrim k
  | .jp _ _ _ b k => codeHasArrPrim b || codeHasArrPrim k
  | .case _ alts d => altsHaveArrPrim alts || optHasArrPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

private def altsHaveArrPrim : List IxCC.Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasArrPrim b || altsHaveArrPrim rest

private def optHasArrPrim : Option IxCC.Fir.Code → Bool
  | none => false
  | some c => codeHasArrPrim c
end

private def progHasArrPrim (F : IxCC.Fir.Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => codeHasArrPrim fd.body
    | none => false

/-- Unified dynamic-`useCells` equivalent of `Own.Plain.Live.liveMapCellsFull` (`useCells = true`)
and `Own.Plain.Live.liveMapFull` (`useCells = false`), avoiding `true`/`false` specialization
cloning of `placeFbipCore`. -/
private def liveMapFullDyn (F : IxCC.Fir.Program)
    (noResetMap : IxCC.Src.NatMap IxCC.Own.Plain.Live.VSet) (useCells : Bool) :
    IxCC.Src.NatMap IxCC.Own.Plain.Code × IxCC.Own.Plain.BorrowSigs × IxCC.Own.Plain.UniqSigs :=
  let borrows := IxCC.Own.Plain.Live.inferBorrowsWith F true useCells
  let annotatedPairs : IxCC.Src.NatMap (IxCC.Own.Plain.Live.ACode × IxCC.Own.Plain.Live.VSet) :=
    F.funs.map fun fd => IxCC.Own.Plain.Live.annotate .leaf fd.body
  let annotatedBodies : IxCC.Src.NatMap IxCC.Own.Plain.Live.ACode := annotatedPairs.map (·.1)
  let uniqs := IxCC.Own.Plain.Live.inferUniqs F borrows annotatedBodies
    (useJoinUniq := useCells) (ensureMap := .leaf) (natCells := useCells)
  let bodies := IxCC.Own.Plain.Live.mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (IxCC.Own.Plain.Live.annotate .leaf fd.body)
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    IxCC.Own.Plain.Live.liveBodyFull F.ctors F.known borrows uniqs bs us (fd.params.map (·.1)) ab lb
      (natCells := useCells) (noReset := noResetMap.getD f .leaf)) 0 1 F.funs
  (bodies, borrows, uniqs)

private def handleOwnPlan (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeBoxedShapeOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := inp.fir
    let useCells := inp.useCells
    if totalParams fir > IxCC.Anf.maxParamTotal then
      .error (1, "own: total parameter count exceeds budget")
    else if !useCells && progHasArrPrim fir then
      .error (3, "own: plain-RC array program routes to StageOwnPlanArr")
    else
      let noReset : IxCC.Src.NatMap IxCC.Own.Plain.Live.VSet :=
        inp.arrL.vars.map fun m => m.map fun _ => ()
      let (bodies, borrows, uniqs) := liveMapFullDyn fir noReset useCells
      let sigs := IxCC.Own.Plain.ownSigs fir bodies borrows uniqs useCells
      if !IxCC.Own.Plain.checkOwnedJ fir bodies borrows uniqs useCells sigs then
        .error (3, "own: FBIP candidate declined; fallback to StageOwnPlanArr")
      else if useCells && !IxCC.Cfg.Rc.noNatCtor fir bodies then
        .error (3, "own: FBIP noNatCtor declined; fallback to StageOwnPlanArr")
      else if !IxCC.Cfg.Rc.programNames fir bodies || !IxCC.Cfg.Rc.sourceDense fir then
        .error (3, "own: FBIP scope declined; fallback to StageOwnPlanArr")
      else
        match IxCC.Cfg.Rc.generate fir bodies with
        | none => .error (3, "own: FBIP Cfg.Rc.generate declined; fallback to StageOwnPlanArr")
        | some rcProg =>
          let uniqSets := IxCC.Cfg.Rc.DropUniq.collectAll fir bodies borrows uniqs sigs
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
              uniqSets
              borrows
              ptrPlan := [] }
          let payload := encodeCfgRawOut out
          let tag := if useCells then "cellsFull" else "full"
          .ok (s!"ownPlan({tag}): funs={rcProg.base.size} cells={useCells} wire={payload.size}B", payload)

def stageOwnPlanRun (req : ByteArray) : ByteArray :=
  match handleOwnPlan req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageOwnPlan
