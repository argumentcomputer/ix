import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.CfgRawCodec
import IxCC.Bootstrap.SelfHost.CfgCodec
import IxCC.Fir.Descent
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.WordDefs

/-!
# Self-Hosted Compiler Stage: Native Array Consumption & NatCells Gates (`CfgRawOut` → `CfgOut`)

100% `for`-loop-free, `Own.Plain`-free, `Cfg.Rc.generate`-free, `DropUniq`-free stage:
- `ArrayNative.verifiedArrLayoutCells` / `verifiedArrLayout`
- `WordDefs.checkedWordDefs`, `libraryRefusalClean`, `ArrayNative.consumeAll`
- `Fir.Descent`, all `NatCells` refusal checks, and `CellTables` materialization into `CfgOut`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageArrConsume

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.CfgRawCodec
open IxCC.Bootstrap.SelfHost.CfgCodec

private def libraryRefusalClean (F : IxCC.Fir.Program) (arrL : IxCC.Cfg.Rc.Raw.ArrLayout)
    (W : IxCC.Cfg.Rc.WordDefs.WordDefs) (slow : IxCC.Rt.NatCells.NatSlow) : Option String :=
  let entries := IxCC.Rt.NatCells.natPrims.filterMap slow.entry
  if entries.isEmpty then none
  else
    let lib := IxCC.Cfg.Rc.NatCells.reachFrom F entries
    let libList := lib.toList.map (·.1)
    let users := IxCC.Cfg.Rc.NatCells.reachFrom F (F.exports.filter fun f => !entries.contains f)
    match (users.toList.map (·.1)).find? lib.contains with
    | some f => some s!"natRep.librarySharing: f{f} is shared between program and Nat library"
    | none =>
      let t := IxCC.Cfg.Rc.NatCells.libraryTaint F libList
      match libList.findSome? fun f => (F.fun? f).bind fun fd =>
          (IxCC.Cfg.Rc.NatCells.wordRefusedCode (arrL.cert.fn f) t f fd.body).map (f, ·) with
      | some (f, (x, op)) =>
        some s!"natRep.libraryOverflow: f{f} x{x} ({op.name}) not bounded below 2^64"
      | none =>
        let cL := IxCC.Cfg.Rc.NatCells.cellsLayout W arrL
        match libList.findSome? fun f => (F.fun? f).bind fun fd =>
            (IxCC.Cfg.Rc.NatCells.cellRefusedCode cL (IxCC.Cfg.Rc.NatCells.regShapes cL f fd) f fd.body).map (f, ·) with
        | some (f, (x, op)) =>
          some s!"natRep.libraryOverflow: f{f} x{x} ({op.name}) may meet a limb cell"
        | none =>
          match libList.findSome? fun f => (F.fun? f).bind fun fd =>
              (IxCC.Cfg.Rc.NatCells.primRefusedCode fd.body).map (f, ·) with
          | some (f, (x, op)) =>
            some s!"natRep.libraryPrim: f{f} x{x} ({op.name}) in a library function"
          | none => none

private def checkInstrsLoop (RG : IxCC.Rt.NatCells.CellTables) (arrL cL : IxCC.Cfg.Rc.Raw.ArrLayout)
    (shapes : IxCC.Src.NatMap IxCC.Shape.Shape) (W : IxCC.Cfg.Rc.WordDefs.WordDefs)
    (f : Nat) : List IxCC.Cfg.Instr → Option String
  | [] => none
  | ins :: rest =>
    match IxCC.Cfg.Rc.NatCells.boxingRefusedInstr RG.toRawTables cL shapes W f ins with
    | some why => some s!"f{f}: {why}"
    | none =>
      match IxCC.Cfg.Rc.NatCells.bigLitRefusedInstr RG f ins with
      | some why => some s!"f{f}: {why}"
      | none =>
        match IxCC.Cfg.Rc.NatCells.rawResultRefusedInstr RG.toRawTables arrL f ins with
        | some why => some s!"f{f}: {why}"
        | none =>
          let miss :=
            if RG.slow.library f then none
            else IxCC.Cfg.Rc.NatCells.missingEntryRefusedInstr RG f ins
          match miss with
          | some why => some s!"f{f}: {why}"
          | none => checkInstrsLoop RG arrL cL shapes W f rest

private def checkBlocksLoop (RG : IxCC.Rt.NatCells.CellTables) (arrL cL : IxCC.Cfg.Rc.Raw.ArrLayout)
    (shapes : IxCC.Src.NatMap IxCC.Shape.Shape) (W : IxCC.Cfg.Rc.WordDefs.WordDefs)
    (f : Nat) (fd : IxCC.Cfg.Fun) : List IxCC.Cfg.Block → Option String
  | [] => none
  | b :: rest =>
    match checkInstrsLoop RG arrL cL shapes W f b.body with
    | some why => some why
    | none =>
      match IxCC.Cfg.Rc.NatCells.boxingRefusedTerm RG.toRawTables W f fd b.term with
      | some why => some s!"f{f}: {why}"
      | none =>
        match IxCC.Cfg.Rc.NatCells.bigLitRefusedTerm RG f b.term with
        | some why => some s!"f{f}: {why}"
        | none => checkBlocksLoop RG arrL cL shapes W f fd rest

private def checkConsumedFunsLoop (F : IxCC.Fir.Program) (RG : IxCC.Rt.NatCells.CellTables)
    (arrL cL : IxCC.Cfg.Rc.Raw.ArrLayout) (W : IxCC.Cfg.Rc.WordDefs.WordDefs) :
    List (IxCC.Fir.FunId × IxCC.Cfg.Fun) → Option String
  | [] => none
  | (f, fd) :: rest =>
    match F.fun? f with
    | none => checkConsumedFunsLoop F RG arrL cL W rest
    | some ffd =>
      let shapes := IxCC.Cfg.Rc.NatCells.regShapes cL f ffd
      match checkBlocksLoop RG arrL cL shapes W f fd fd.blocks with
      | some why => some why
      | none => checkConsumedFunsLoop F RG arrL cL W rest

private def checkFirBoundsLoop (arrL : IxCC.Cfg.Rc.Raw.ArrLayout) :
    List (IxCC.Fir.FunId × IxCC.Fir.Fun) → Option String
  | [] => none
  | (f, fd) :: rest =>
    if !((arrL.vars.getD f .leaf).toList.all fun e => decide (e.1 < fd.vars)) then
      some s!"natRep.layoutKeys: f{f}"
    else if !((IxCC.Cfg.Rc.NatCells.regShapes arrL f fd).toList.all fun (y, σ) =>
        !σ.le (.natLt (2 ^ 64)) || ((arrL.cert.fn f).var y).le (.natLt (2 ^ 64))) then
      some s!"natRep.regBound: f{f}"
    else checkFirBoundsLoop arrL rest

private def checkSlowEntriesClean (RG : IxCC.Rt.NatCells.CellTables)
    (slow : IxCC.Rt.NatCells.NatSlow) : List IxCC.Lam.Prim → Option String
  | [] => none
  | op :: rest =>
    match slow.entry op with
    | none => checkSlowEntriesClean RG slow rest
    | some g =>
      if !((RG.paramWidths g 0).all (·.isNone) && (RG.retWidth g).isNone) then
        some s!"library entry f{g} of Nat primitive has raw parameter or result"
      else checkSlowEntriesClean RG slow rest

private def checkNatCellsGatesClean (F : IxCC.Fir.Program) (l : IxCC.Cfg.Rc.Native.Layout)
    (arrL cL : IxCC.Cfg.Rc.Raw.ArrLayout) (W : IxCC.Cfg.Rc.WordDefs.WordDefs)
    (consumed : IxCC.Cfg.Program) (RG : IxCC.Rt.NatCells.CellTables)
    (slow : IxCC.Rt.NatCells.NatSlow) : Option String :=
  if !IxCC.Cfg.Rc.WordDefs.programDefsNodup consumed then
    some "natCells: duplicate register definition in consumed program"
  else if !IxCC.Cfg.Rc.WordDefs.checkWordDefs consumed l arrL W then
    some "natCells: word-defined registers fail check on consumed program"
  else match IxCC.Cfg.Rc.WordDefs.packedStoreRefusal F arrL W with
  | some (f, x) => some s!"natRep.packedStore: f{f} x{x}"
  | none =>
    match IxCC.Cfg.Rc.ArrayNative.packedToListRefusal F arrL with
    | some (f, x) => some s!"natRep.packedToList: f{f} x{x}"
    | none =>
      let libList := IxCC.Cfg.Rc.NatCells.descentLib F slow
      let descentCert := IxCC.Fir.Descent.produce F libList
      if !IxCC.Fir.Descent.check F libList descentCert then
        some "natRep.libraryDescent: library function has no descent certificate"
      else match checkConsumedFunsLoop F RG arrL cL W consumed.funs.toList with
      | some e => some e
      | none =>
        if !(IxCC.Src.NatMap.invB F.funs && IxCC.Src.NatMap.invNestedB arrL.vars) then
          some "natRep.mapInv: invalid trie invariant"
        else match checkFirBoundsLoop arrL F.funs.toList with
        | some e => some e
        | none => checkSlowEntriesClean RG slow IxCC.Rt.NatCells.natPrims

private def collectCheckedVars (effL : IxCC.Cfg.Rc.Raw.ArrLayout) :
    List (IxCC.Fir.FunId × IxCC.Src.NatMap IxCC.Src.Width) → List (IxCC.Fir.FunId × List IxCC.Fir.Var)
  | [] => []
  | (f, vm) :: rest =>
    let xs := vm.toList.filterMap fun (x, _) => if effL.checkedVar f x then some x else none
    let more := collectCheckedVars effL rest
    if xs.isEmpty then more else (f, xs) :: more

private def natMapSetToList (m : IxCC.Src.NatMap IxCC.Src.NatSet) :
    List (IxCC.Fir.FunId × List IxCC.Fir.Var) :=
  m.toList.filterMap fun (f, s) =>
    let xs := s.toList.map Prod.fst
    if xs.isEmpty then none else some (f, xs)

private def handleArrConsume (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeCfgRawOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := inp.fir
    let P := inp.rcProg
    let useCells := inp.useCells
    let ll : IxCC.Rt.Rc.Array.ListLayout := {}
    if P.base.ctors.any (·.key == .arr) then
      .error (1, "constructor table must not contain reserved array key")
    else if P.base.known.natZero == some .arr || P.base.known.natSucc == some .arr then
      .error (1, "known Nat constructors must not use reserved array key")
    else if !ll.ok then
      .error (1, "list layout tags exceed physical header")
    else if !((!fir.hasToList && (IxCC.Fir.listCtors P.base.ctors P.base.known).isNone) ||
        IxCC.Cfg.Rc.ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) then
      .error (1, "list constructor pins must match list layout")
    else match IxCC.Rt.checkSwitches P.base with
    | .error e => .error (1, e.render)
    | .ok () =>
      if P.base.exports.isEmpty then .error (1, "no exports")
      else
        let l : IxCC.Cfg.Rc.Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        if !l.ctors.all (fun c => (IxCC.Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) then
          .error (1, "constructor table has layout counted heap does not allocate")
        else
          let arrL := inp.arrL
          let slow0 : IxCC.Rt.NatCells.NatSlow := { entry := fun op => inp.slowEntries.lookup op }
          let W := if useCells then IxCC.Cfg.Rc.WordDefs.checkedWordDefs P.base l arrL else {}
          let libRef := if useCells then libraryRefusalClean fir arrL W slow0 else none
          match libRef with
          | some why => .error (1, why)
          | none =>
            let effL := if useCells then IxCC.Cfg.Rc.NatCells.cellsLayout W arrL else arrL
            match IxCC.Cfg.Rc.ArrayNative.consumeAll P effL inp.uniqSets true useCells with
            | .error e => .error (1, e)
            | .ok pairs =>
              let consumed : IxCC.Cfg.Program := { P.base with funs := IxCC.Src.NatMap.ofList pairs }
              let finalize : Except (UInt8 × String)
                  (List IxCC.Fir.FunId × List (IxCC.Fir.FunId × List IxCC.Fir.Var) × List (IxCC.Fir.FunId × List IxCC.Fir.Var)) :=
                if useCells then
                  let entries := IxCC.Rt.NatCells.natPrims.filterMap slow0.entry
                  let libMap := IxCC.Cfg.Rc.NatCells.reachFrom fir entries
                  let slowFull : IxCC.Rt.NatCells.NatSlow :=
                    { slow0 with
                      library := libMap.contains
                      inc := some l.incWrapper
                      dec := some l.decWrapper
                      freeLeaf := some (IxCC.Cfg.Rc.ArrayNative.freeLeafId l)
                      unique := some (IxCC.Cfg.Rc.ArrayUniq.ensureUniqId l (.packed .w64)) }
                  let b64Map := IxCC.Cfg.Rc.NatCells.boundedRegs arrL fir
                  let b63Map := IxCC.Cfg.Rc.NatCells.boundedRegs63 arrL fir
                  let RG := IxCC.Cfg.Rc.NatCells.cellTables l effL consumed slowFull b64Map b63Map
                  match checkNatCellsGatesClean fir l arrL effL W consumed RG slow0 with
                  | some why => .error (1, why)
                  | none => .ok (libMap.toList.map Prod.fst, natMapSetToList b64Map, natMapSetToList b63Map)
                else .ok ([], [], [])
              match finalize with
              | .error e => .error e
              | .ok (slowLib, b64, b63) =>
                let varsWidths := effL.vars.toList.map fun (f, vm) => (f, vm.toList)
                let retsWidths := effL.rets.toList
                let checkedVars := collectCheckedVars effL effL.vars.toList
                let out : CfgOut :=
                  { cmd := inp.cmd
                    flags := inp.flags
                    packTail := inp.packTail
                    rootAddr := inp.rootAddr
                    reachedCount := inp.reachedCount
                    names := inp.names
                    useCells
                    consumed
                    slowEntries := inp.slowEntries
                    slowLib
                    varsWidths
                    retsWidths
                    checkedVars
                    bounded64 := b64
                    bounded63 := b63
                    ptrPlan := inp.ptrPlan }
                let payload := encodeCfgOut out
                .ok (s!"arrConsume: cfgFuns={consumed.size} cells={useCells} ptrEq={inp.ptrPlan.length} wire={payload.size}B", payload)

def stageArrConsumeRun (req : ByteArray) : ByteArray :=
  match handleArrConsume req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageArrConsume
