import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Bootstrap.SelfHost.ShapeCodec
import IxCC.Own.Plain.Syntax
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Cfg.Rc.ArrayNative

/-!
# Self-Hosted Compiler Stage: Packed-Exports NatCells Boxing & Shape Inference (`FirOut` → `BoxedShapeOut` / dump)

Dedicated first-order stage for `--packed-exports` (`(flags &&& 0x10) != 0 && (flags &&& 0x08) == 0`),
matching `IxCC.Recheck.NatCells.{produceObject, dumpCells}` with `packedExports := true`:
- `Fir.ShapeInfer.inferPackedExportParams (Own.Plain.plainLowerFir inp.fir)`
- `Cfg.Rc.Raw.exportParamsOfMap rootParams`
- `Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns inp.fir`
- `Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDyns fir` (single hoisted call)
- `Cfg.Rc.Raw.arrLayoutOkWith expParams fir arrL`
- Supports `--dump-ir natcells` (`cmd == 4`) with pure first-order formatting (zero closures).

Zero `Box.run`, zero `verifiedArrLayout`, zero `arrLayoutOk`, zero `Own.Plain.Live`,
zero `Cfg.Rc.generate`, zero `ArrayNative.consumeAll`, zero `reprStr`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageShapeBoxPacked

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.FirCodec
open IxCC.Bootstrap.SelfHost.ShapeCodec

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

private def findMissingOpInList (entries : List (IxCC.Lam.Prim × IxCC.Fir.FunId)) :
    List IxCC.Lam.Prim → Option IxCC.Lam.Prim
  | [] => none
  | op :: rest =>
    match entries.lookup op with
    | none => some op
    | some _ => findMissingOpInList entries rest

private def missingSlowOpLoop (F : IxCC.Fir.Program)
    (entries : List (IxCC.Lam.Prim × IxCC.Fir.FunId)) :
    List (IxCC.Fir.FunId × Unit) → Option IxCC.Lam.Prim
  | [] => none
  | (f, _) :: rest =>
    match F.fun? f with
    | none => missingSlowOpLoop F entries rest
    | some fd =>
      match findMissingOpInList entries (usedCodeClean F.known.natSucc fd.body) with
      | some op => some op
      | none => missingSlowOpLoop F entries rest

private def missingSlowOp (F : IxCC.Fir.Program) (users : List IxCC.Fir.FunId)
    (entries : List (IxCC.Lam.Prim × IxCC.Fir.FunId)) : Option IxCC.Lam.Prim :=
  missingSlowOpLoop F entries (IxCC.Cfg.Rc.NatCells.reachFrom F users).toList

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

private def collectDiagReasons (op : IxCC.Lam.Prim) :
    List (Option IxCC.Lam.Prim × String) → List String
  | [] => []
  | (o, msg) :: rest =>
    if o == some op then msg :: collectDiagReasons op rest
    else collectDiagReasons op rest

private def slowCheckedClean (F : IxCC.Fir.Program) (natEntries : List IxCC.Lam.Prim)
    (nUser : Nat) (diags : List (Option IxCC.Lam.Prim × String)) :
    Except (String × String) (List (IxCC.Lam.Prim × IxCC.Fir.FunId)) :=
  let pairs := natEntries.zip (F.exports.drop nUser)
  match checkSlowAbis F pairs with
  | .error e => .error e
  | .ok () =>
    match missingSlowOp F (F.exports.take nUser) pairs with
    | some op =>
      let why := collectDiagReasons op diags
      .error ("natlib.missing",
        s!"{op.name}: the closure carries no checked library entry{if why.isEmpty then "" else s!" ({"; ".intercalate why})"}")
    | none => .ok pairs

private def keyBaseClean : IxCC.Key.GKey → IxCC.Key.GKey
  | .spec g _ | .worker g _ => keyBaseClean g
  | g => g

private def renderGKeyClean : IxCC.Key.GKey → String
  | .const c _ => s!"const {c}"
  | .byName c _ => s!"byName {c}"
  | .recStar r _ => s!"rec* {r}"
  | .wrapper _ _ => "wrapper"
  | .spec g _ => s!"spec ({renderGKeyClean g})"
  | .worker g _ => s!"worker ({renderGKeyClean g})"
  | .lam g _ => s!"lam ({renderGKeyClean g})"
  | .dispatch n => s!"dispatch {n}"
  | .entry g n => s!"entry {n} ({renderGKeyClean g})"

private def funLabelClean (F : IxCC.Fir.Program) (f : IxCC.Fir.FunId) : String :=
  match F.fun? f with
  | some fd =>
    match keyBaseClean fd.key with
    | .const c _ | .byName c _ | .recStar c _ => s!"f{f} (constant c{c})"
    | _ => s!"f{f} ({renderGKeyClean fd.key})"
  | none => s!"f{f}"

private def renderIndent (n : Nat) : String :=
  String.ofList (List.replicate (2 * n) ' ')

private def renderCtorKeyClean : IxCC.Key.CtorKey → String
  | .src c => s!"C{c}"
  | .clo g n => s!"clo({renderGKeyClean g},{n})"
  | .arr => "arr"

private def renderArgClean : IxCC.Fir.Arg → String
  | .var x => s!"v{x}"
  | .lit (.nat n) => toString n
  | .lit (.str s) => s!"\"{s}\""
  | .erased => "□"

private def renderArgsClean : List IxCC.Fir.Arg → String
  | [] => ""
  | [a] => renderArgClean a
  | a :: rest => s!"{renderArgClean a} {renderArgsClean rest}"

private def renderVarsClean : List IxCC.Fir.Var → String
  | [] => ""
  | [v] => s!"v{v}"
  | v :: rest => s!"v{v} {renderVarsClean rest}"

private def renderRhsClean : IxCC.Fir.Rhs → String
  | .arg a => renderArgClean a
  | .ctor c as => s!"{renderCtorKeyClean c.key}#{c.tag} [{renderArgsClean as}]"
  | .proj x c i => s!"v{x}.{renderCtorKeyClean c}.{i}"
  | .prim p as => s!"{p.name} {renderArgsClean as}"
  | .call f as => s!"call f{f} {renderArgsClean as}"

mutual
private def renderCodeClean (ind : Nat) : IxCC.Fir.Code → String
  | .bind x r k => s!"{renderIndent ind}v{x} := {renderRhsClean r}\n{renderCodeClean ind k}"
  | .jp j ps r b k =>
    let vs := renderVarsClean ps
    s!"{renderIndent ind}jp{if r then " rec" else ""} j{j} {vs} =\n{renderCodeClean (ind + 1) b}{renderCodeClean ind k}"
  | .jmp j as => s!"{renderIndent ind}jmp j{j} {renderArgsClean as}\n"
  | .case x alts d =>
    s!"{renderIndent ind}case v{x}\n{renderAltsClean ind alts}{renderOptClean ind d}"
  | .ret a => s!"{renderIndent ind}ret {renderArgClean a}\n"
  | .tcall f as => s!"{renderIndent ind}tcall f{f} {renderArgsClean as}\n"
  | .trap => s!"{renderIndent ind}trap\n"

private def renderAltsClean (ind : Nat) : List IxCC.Fir.Alt → String
  | [] => ""
  | .mk k b :: rest =>
    s!"{renderIndent ind}| {renderCtorKeyClean k} =>\n{renderCodeClean (ind + 1) b}{renderAltsClean ind rest}"

private def renderOptClean (ind : Nat) : Option IxCC.Fir.Code → String
  | none => ""
  | some c => s!"{renderIndent ind}| _ =>\n{renderCodeClean (ind + 1) c}"
end

private def renderExportsClean : List IxCC.Fir.FunId → String
  | [] => ""
  | [f] => toString f
  | f :: rest => s!"{f}, {renderExportsClean rest}"

private def renderParamsClean : List (IxCC.Fir.Var × IxCC.Fir.Rep) → String
  | [] => ""
  | [(x, _)] => s!"v{x}"
  | (x, _) :: rest => s!"v{x} {renderParamsClean rest}"

private def renderFunsClean : List (IxCC.Fir.FunId × IxCC.Fir.Fun) → String
  | [] => ""
  | (f, fd) :: rest =>
    s!"f{f} [{renderGKeyClean fd.key}] {renderParamsClean fd.params} =\n{renderCodeClean 1 fd.body}{renderFunsClean rest}"

private def renderFirClean (P : IxCC.Fir.Program) : String :=
  s!"exports [{renderExportsClean P.exports}]\n{renderFunsClean P.funList}"

private def renderWidthOpt : Option IxCC.Src.Width → String
  | some w => s!"w{w.bits}"
  | none => "tagged"

private def renderRawVars (S : IxCC.Src.NatMap IxCC.Shape.Shape) :
    List (IxCC.Fir.Var × IxCC.Src.Width) → String
  | [] => ""
  | [(x, w)] => s!"x{x}:w{w.bits}:{IxCC.Fir.ShapeInfer.render (S.getD x .any)}"
  | (x, w) :: rest => s!"x{x}:w{w.bits}:{IxCC.Fir.ShapeInfer.render (S.getD x .any)} {renderRawVars S rest}"

private def renderKeyVars {α : Type} : List (IxCC.Fir.Var × α) → String
  | [] => ""
  | [(x, _)] => s!"x{x}"
  | (x, _) :: rest => s!"x{x} {renderKeyVars rest}"

private def renderDumpFuns (F : IxCC.Fir.Program) (L : IxCC.Cfg.Rc.Raw.ArrLayout)
    (W : IxCC.Cfg.Rc.WordDefs.WordDefs) (C : IxCC.Cfg.Rc.Raw.ArrLayout) :
    List (IxCC.Fir.FunId × IxCC.Fir.Fun) → List String
  | [] => []
  | (f, fd) :: rest =>
    let S := IxCC.Cfg.Rc.NatCells.regShapes L f fd
    let raw := renderRawVars S (L.vars.getD f .leaf).toList
    let ws := renderKeyVars (W.vars.getD f .leaf).toList
    let kept := renderKeyVars (C.vars.getD f .leaf).toList
    let entry := s!"{funLabelClean F f}\n  raw [{raw}] ret \
      {renderWidthOpt (L.retWidth f)}:{IxCC.Fir.ShapeInfer.render (L.cert.fn f).ret}\n  \
      words [{ws}] ret {W.ret f}\n  \
      cells raw [{kept}] ret {renderWidthOpt (C.retWidth f)}"
    entry :: renderDumpFuns F L W C rest

private def renderNatCellsDump (F : IxCC.Fir.Program) (L : IxCC.Cfg.Rc.Raw.ArrLayout) : String :=
  let W := IxCC.Cfg.Rc.NatCells.Box.wordDefs F L
  let C := IxCC.Cfg.Rc.NatCells.cellsLayout W L
  let funs := renderDumpFuns F L W C F.funs.toList
  "\n".intercalate (["== natcells =="] ++ funs ++ ["== fir after Box ==", renderFirClean F])

private def handleShapeBoxPacked (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeFirOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let (rootParams, seedDyns) :=
      IxCC.Fir.ShapeInfer.inferPackedExportParams (IxCC.Own.Plain.plainLowerFir inp.fir)
    let expParams := IxCC.Cfg.Rc.Raw.exportParamsOfMap rootParams
    let boxed := IxCC.Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns inp.fir
    let firC := IxCC.Own.Plain.plainLowerFir boxed
    let arrL := IxCC.Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDyns firC
    if inp.cmd == 4 then
      let dumpBytes := (renderNatCellsDump firC arrL).toUTF8
      let payload := wAppend (wEmpty dumpBytes.size) dumpBytes
      .ok (s!"shapeBoxPacked(dump-natcells): firFuns={firC.size} bytes={payload.size}B", payload)
    else
      match slowCheckedClean firC inp.natEntries inp.nUser inp.natDiags with
      | .error (code, msg) => .error (1, s!"natlib ({code}): {msg}")
      | .ok slowEntries =>
        if !IxCC.Cfg.Rc.Raw.arrLayoutOkWith expParams firC arrL then
          .error (1, "verified packed-exports array layout check declined")
        else
          let out : BoxedShapeOut :=
            { cmd := inp.cmd
              flags := inp.flags
              packTail := inp.packTail
              rootAddr := inp.rootAddr
              reachedCount := inp.reachedCount
              names := inp.names
              useCells := true
              fir := firC
              slowEntries
              arrL }
          let payload := encodeBoxedShapeOut out
          .ok (s!"shapeBoxPacked: firFuns={firC.size} wire={payload.size}B", payload)

def stageShapeBoxPackedRun (req : ByteArray) : ByteArray :=
  match handleShapeBoxPacked req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageShapeBoxPacked
