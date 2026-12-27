import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.CfgCodec
import IxOS.SelfHost.LirCodec
import IxOS.SelfHost.RtLowerClean
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.NatCells
import IxCC.Lir.Gc

/-!
# Self-Hosted Compiler Stage 6: Runtime Lowering & LIR Compaction (`CfgOut` → `LowerOut`)

100% pure, `StateT`-free, `ShapeInfer`-free, `Own.Plain`-free stage running:
- Reconstruction of `RawTables` / `CellTables` directly from materialized `CfgOut` maps
- First-order `RtLowerClean.functionsCells` (Counted-Cells) / `RtLowerClean.functions` (Plain-RC)
- `ArrayNative.rawProgram`, `NatCells.wrapRoots`, `Public.dropWrapper`, `Lir.Program.check`
- `Lir.Gc.compactExports` + materialization of `Xl.Env` clobbers and `ArgRep`s into `LowerOut`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageRtLir

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.CfgCodec
open IxOS.SelfHost.LirCodec

private def buildNestedWidthMap :
    List (IxCC.Fir.FunId × List (IxCC.Fir.Var × IxCC.Src.Width)) →
    IxCC.Src.NatMap (IxCC.Src.NatMap IxCC.Src.Width)
  | [] => .leaf
  | (f, xs) :: rest => (buildNestedWidthMap rest).insert f (IxCC.Src.NatMap.ofList xs)

private def buildNestedSetMap :
    List (IxCC.Fir.FunId × List IxCC.Fir.Var) → IxCC.Src.NatMap IxCC.Src.NatSet
  | [] => .leaf
  | (f, xs) :: rest =>
    let s := xs.foldl IxCC.Src.NatSet.insert .leaf
    (buildNestedSetMap rest).insert f s

private def buildRawTablesFromMaps (l : IxCC.Cfg.Rc.Native.Layout) (consumed : IxCC.Cfg.Program)
    (varsMap : IxCC.Src.NatMap (IxCC.Src.NatMap IxCC.Src.Width))
    (retsMap : IxCC.Src.NatMap IxCC.Src.Width)
    (chkMap : IxCC.Src.NatMap IxCC.Src.NatSet) : IxCC.Rt.LowerRaw.RawTables where
  base := { IxCC.Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  varWidth := fun f x => (varsMap.getD f .leaf).get? x
  checkedVar := fun f x => (chkMap.getD f .leaf).contains x
  mulCap := fun f x => IxCC.Rt.LowerRaw.mulCaps consumed f x
  paramWidths := fun g b =>
    if g < l.sourceCount then
      match consumed.fun? g with
      | none => []
      | some fd =>
        match fd.blocks[b]? with
        | none => []
        | some blk => blk.params.map fun p => (varsMap.getD g .leaf).get? p.1
    else IxCC.Cfg.Rc.ArrayNative.runtimeParamWidths l g
  retWidth := fun g =>
    if g < l.sourceCount then retsMap.get? g
    else IxCC.Cfg.Rc.ArrayNative.runtimeRetWidth l g

private def buildCellTablesFromMaps (l : IxCC.Cfg.Rc.Native.Layout) (consumed : IxCC.Cfg.Program)
    (R : IxCC.Rt.LowerRaw.RawTables) (slow : IxCC.Rt.NatCells.NatSlow)
    (b64Map b63Map : IxCC.Src.NatMap IxCC.Src.NatSet) : IxCC.Rt.NatCells.CellTables :=
  let imm : IxCC.Src.NatMap IxCC.Src.NatSet :=
    IxCC.Src.NatMap.ofList (consumed.funs.toList.map fun (f, fd) =>
      (f, IxCC.Rt.NatCells.immVarsOf (R.varWidth f) fd))
  { R with
    slow
    immVar := fun f x => (imm.getD f .leaf).contains x
    leafAlloc := some (IxCC.Cfg.Rc.ArrayNative.packedOpsFns l .w64).alloc
    below64 := fun f x => (b64Map.getD f .leaf).contains x
    below63 := fun f x => (b63Map.getD f .leaf).contains x
    satParams := fun g =>
      if g < l.sourceCount then [] else IxCC.Cfg.Rc.ArrayNative.runtimeSatParams l g }

private def cellsUserRootsClean (slow : IxCC.Rt.NatCells.NatSlow)
    (roots : List (IxCC.Fir.FunId × String)) : List (IxCC.Fir.FunId × String) :=
  roots.filter fun (f, _) => !IxCC.Rt.NatCells.natPrims.any fun op => slow.entry op == some f

private def cellsRepsClean (lowered : IxCC.Cfg.Rc.Public.Lowered) (natCells : Bool)
    (f : IxCC.Lir.FunId) : Option (List IxCC.Xv.Stacking.ArgRep) :=
  if natCells && lowered.runtime.roots.any (·.1 ≤ f) then
    lowered.runtime.program.funcs[f]?.map fun fn => fn.params.map fun _ => .word
  else
    lowered.reps f

private def handleRtLir (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeCfgOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let consumed := inp.consumed
    match consumed.exports.head? with
    | none => .error (1, "no exports")
    | some main =>
      let l : IxCC.Cfg.Rc.Native.Layout :=
        ⟨consumed.size, consumed.ctors.filter (fun c => c.arity > 0)⟩
      let ll : IxCC.Rt.Rc.Array.ListLayout := {}
      let varsMap := buildNestedWidthMap inp.varsWidths
      let retsMap := IxCC.Src.NatMap.ofList inp.retsWidths
      let chkMap := buildNestedSetMap inp.checkedVars
      let rtables := buildRawTablesFromMaps l consumed varsMap retsMap chkMap
      let named := consumed.exports.zipIdx.map fun (f, i) =>
        (f, IxCC.Rt.Lower.symbolOf ((inp.names[i]?).getD s!"root{i}"))
      let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
      let libSet := inp.slowLib.foldl IxCC.Src.NatSet.insert .leaf
      let slow : IxCC.Rt.NatCells.NatSlow :=
        { entry := fun op => inp.slowEntries.lookup op
          library := libSet.contains
          inc := some l.incWrapper
          dec := some l.decWrapper
          freeLeaf := some (IxCC.Cfg.Rc.ArrayNative.freeLeafId l)
          unique := some (IxCC.Cfg.Rc.ArrayUniq.ensureUniqId l (.packed .w64)) }
      let rawFuncsRes : Except String (List IxCC.Lir.Func) :=
        if inp.useCells then
          let b64Map := buildNestedSetMap inp.bounded64
          let b63Map := buildNestedSetMap inp.bounded63
          let ctables := buildCellTablesFromMaps l consumed rtables slow b64Map b63Map
          IxOS.SelfHost.RtLowerClean.functionsCells ctables consumed (List.range consumed.size)
        else
          IxOS.SelfHost.RtLowerClean.functions rtables consumed roots (List.range consumed.size)
      match rawFuncsRes with
      | .error e => .error (1, e)
      | .ok rawFuncs =>
        let base : IxCC.Lir.Program :=
          (IxCC.Cfg.Rc.ArrayNative.rawProgram l rawFuncs main ll).splitCriticalEdges
        let userRoots := cellsUserRootsClean slow roots
        let program0 :=
          if inp.useCells then IxCC.Cfg.Rc.NatCells.wrapRoots l consumed userRoots base else base
        let rootsFinal :=
          if inp.useCells then IxCC.Cfg.Rc.NatCells.wrappedRoots base.funcs.size userRoots else roots
        match program0.check with
        | .error e => .error (1, e)
        | .ok () =>
          let drop := program0.funcs.size
          let program : IxCC.Lir.Program :=
            { program0 with funcs := program0.funcs.push (IxCC.Cfg.Rc.Public.dropWrapper l.decProc) }
          match program.check with
          | .error e => .error (1, e)
          | .ok () =>
            let lowered : IxCC.Cfg.Rc.Public.Lowered :=
              { runtime := { program, init := l.init, natPow := l.init + 1, natGcd := l.init + 2,
                             roots := rootsFinal }
                drop }
            let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports lowered.runtime.program
            let baseEnv : IxCC.Xv.Xl.Env := {}
            let remappedReps :=
              IxCC.Lir.Gc.remapReps gcMap (cellsRepsClean lowered inp.useCells)
            let nFuncs := compactLir.funcs.size
            let envClobbers := Array.replicate nFuncs IxCC.X86.SysV.callerSaved.toList
            let reps := (Array.range nFuncs).map remappedReps
            let out : LowerOut :=
              { cmd := inp.cmd
                flags := inp.flags
                packTail := inp.packTail
                rootAddr := inp.rootAddr
                reachedCount := inp.reachedCount
                useCells := inp.useCells
                lir := compactLir
                envAllowRbp := baseEnv.allowRbp
                envClobbers
                reps }
            let payload := encodeLowerOut out
            .ok (s!"rt+lir: lirFuncs={nFuncs} wire={payload.size}B", payload)

def stageRtLirRun (req : ByteArray) : ByteArray :=
  match handleRtLir req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageRtLir
