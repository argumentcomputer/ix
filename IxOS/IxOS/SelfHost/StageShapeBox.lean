import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.FirCodec
import IxOS.SelfHost.ShapeCodec
import IxCC.Own.Plain.Syntax
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Cfg.Rc.ArrayNative

/-!
# Self-Hosted Compiler Stage: NatCells Boxing & Shape Inference (`FirOut` → `BoxedShapeOut`)

Isolates `IxCC.Fir.ShapeInfer` completely in its own clean stage:
- `NatCells.Box.run` + `Own.Plain.plainLowerFir` + `slowCheckedClean`
- `ArrayNative.verifiedArrLayoutCells` / `verifiedArrLayout` + `Raw.arrLayoutOk` / `Raw.arrLayoutRefusal`

Zero `Own.Plain.Live`, zero `Own.Plain.checkOwned`, zero `Cfg.Rc.generate`,
zero `ArrayNative.consumeAll`, zero `WordDefs`, zero `Fir.Descent`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageShapeBox

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.FirCodec
open IxOS.SelfHost.ShapeCodec

private def usedRhsClean (succ : Option IxCC.Key.CtorKey) : IxCC.Fir.Rhs → List IxCC.Lam.Prim
  | .prim op _ => if IxCC.Rt.NatCells.natPrims.contains op then [op] else []
  | .proj _ c _ => if succ == some c then [.natPred] else []
  | _ => []

mutual
private def usedCodeClean (succ : Option IxCC.Key.CtorKey) : IxCC.Fir.Code → List IxCC.Lam.Prim
  | .bind _ r k => usedRhsClean succ r ++ usedCodeClean succ k
  | .jp _ _ _ b k => usedCodeClean succ b ++ usedCodeClean succ k
  | .case _ alts d => usedAltsClean succ alts ++ usedOptClean succ d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

private def usedAltsClean (succ : Option IxCC.Key.CtorKey) :
    List IxCC.Fir.Alt → List IxCC.Lam.Prim
  | [] => []
  | .mk _ b :: rest => usedCodeClean succ b ++ usedAltsClean succ rest

private def usedOptClean (succ : Option IxCC.Key.CtorKey) :
    Option IxCC.Fir.Code → List IxCC.Lam.Prim
  | none => []
  | some c => usedCodeClean succ c
end

private def missingSlowOp (F : IxCC.Fir.Program) (users : List IxCC.Fir.FunId)
    (entries : List (IxCC.Lam.Prim × IxCC.Fir.FunId)) : Option IxCC.Lam.Prim :=
  (IxCC.Cfg.Rc.NatCells.reachFrom F users).toList.findSome? fun (f, _) =>
    ((F.fun? f).map fun fd => usedCodeClean F.known.natSucc fd.body).bind fun ops =>
      ops.find? fun op => (entries.lookup op).isNone

private def checkSlowAbis (F : IxCC.Fir.Program) :
    List (IxCC.Lam.Prim × IxCC.Fir.FunId) → Except (String × String) Unit
  | [] => .ok ()
  | (op, g) :: rest =>
    match F.fun? g with
    | none => .error ("natlib.abi", s!"{op.name}: entry f{g} is absent")
    | some fd =>
      if fd.params.length != op.arity then
        .error ("natlib.abi", s!"{op.name}: entry f{g} takes {fd.params.length} args, expected {op.arity}")
      else checkSlowAbis F rest

private def slowCheckedClean (F : IxCC.Fir.Program) (natEntries : List IxCC.Lam.Prim)
    (nUser : Nat) (diags : List (Option IxCC.Lam.Prim × String)) :
    Except (String × String) (List (IxCC.Lam.Prim × IxCC.Fir.FunId)) :=
  let pairs := natEntries.zip (F.exports.drop nUser)
  match checkSlowAbis F pairs with
  | .error e => .error e
  | .ok () =>
    match missingSlowOp F (F.exports.take nUser) pairs with
    | some op =>
      let why := (diags.filter (·.1 == some op)).map (·.2)
      .error ("natlib.missing",
        s!"{op.name}: the closure carries no checked library entry{if why.isEmpty then "" else s!" ({"; ".intercalate why})"}")
    | none => .ok pairs

private def handleShapeBox (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeFirOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let wantCells := (inp.flags &&& 0x08) == 0
    let prep : Except (UInt8 × String) (Bool × IxCC.Fir.Program × List (IxCC.Lam.Prim × IxCC.Fir.FunId)) :=
      if wantCells then
        let boxed := IxCC.Cfg.Rc.NatCells.Box.run inp.fir
        let firC := IxCC.Own.Plain.plainLowerFir boxed
        match slowCheckedClean firC inp.natEntries inp.nUser inp.natDiags with
        | .ok s => .ok (true, firC, s)
        | .error (code, msg) =>
          if code == "natlib.missing" && inp.natEntries.isEmpty then
            .ok (false, IxCC.Own.Plain.plainLowerFir inp.fir, [])
          else .error (1, s!"natlib ({code}): {msg}")
      else .ok (false, IxCC.Own.Plain.plainLowerFir inp.fir, [])
    match prep with
    | .error e => .error e
    | .ok (useCells, fir, slowEntries) =>
      let arrL :=
        if useCells then IxCC.Cfg.Rc.ArrayNative.verifiedArrLayoutCells fir
        else IxCC.Cfg.Rc.ArrayNative.verifiedArrLayout fir
      if !IxCC.Cfg.Rc.Raw.arrLayoutOk fir arrL then
        .error (1, IxCC.Cfg.Rc.Raw.arrLayoutRefusal fir arrL)
      else
        let out : BoxedShapeOut :=
          { cmd := inp.cmd
            flags := inp.flags
            packTail := inp.packTail
            rootAddr := inp.rootAddr
            reachedCount := inp.reachedCount
            names := inp.names
            useCells
            fir
            slowEntries
            arrL }
        let payload := encodeBoxedShapeOut out
        .ok (s!"shapeBox: firFuns={fir.size} cells={useCells} wire={payload.size}B", payload)

def stageShapeBoxRun (req : ByteArray) : ByteArray :=
  match handleShapeBox req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageShapeBox
