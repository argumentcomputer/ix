import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.ShapeCodec
import IxCC.Bootstrap.SelfHost.CfgRawCodec
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.PreLoopAlias
import IxCC.Cfg.Rc.Lower
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.DropUniq
import IxCC.Anf.Budget

/-!
# Self-Hosted Compiler Stage: Array / Borrow / Liveness Ownership Fallback (`BoxedShapeOut` → `CfgRawOut`)

Companion fallback stage for `StageOwnPlan` (invoked when `StageOwnPlan` returns status `3`,
i.e. when FBIP `reset`/`reuse` is declined or when compiling plain-RC array programs):
1. `liveMapArrCells` (`useCells = true`) / `liveMapArr` (`useCells = false`) — reusing the
   already-certified `inp.arrL.cert` directly (ZERO redundant `Fir.ShapeInfer` pass!)
2. `liveMapWithArrCells` (`useCells = true`) / `liveMapWithArr` (`useCells = false`)
3. `liveBodyWith .leaf []` (array-safe zero-borrow fallback for plain-RC)
4. `Own.Plain.Live.liveMap fir useCells`

Uses a single dynamic `useCells` parameter throughout (zero `true`/`false` specialization cloning),
zero `Fir.ShapeInfer`, and zero `placeFbipCore` dependency.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageOwnPlanArr

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.ShapeCodec
open IxCC.Bootstrap.SelfHost.CfgRawCodec
open IxCC.Own.Plain.Live (VSet)

private def totalParams (F : IxCC.Fir.Program) : Nat :=
  F.funList.foldl (fun n (_, fd) => n + fd.params.length) 0

private def sameArrShapeClean (fs : IxCC.Fir.Shape.FunShapes) (dst src : IxCC.Fir.Var) : Bool :=
  match fs.var src, fs.var dst with
  | .arr es _, .arr ed _ => es.elemKind == ed.elemKind
  | _, _ => false

private def addMaskedVarsClean (mask : List Bool) (args : List IxCC.Fir.Arg) (acc : VSet) : VSet :=
  match mask, args with
  | true :: ms, .var v :: as => addMaskedVarsClean ms as (IxCC.Src.NatSet.insert acc v)
  | _ :: ms, _ :: as => addMaskedVarsClean ms as acc
  | _, _ => acc

private def addMaskedVarsIfClean (mask : List Bool) (args : List IxCC.Fir.Arg)
    (keep : VSet) (acc : VSet) : VSet :=
  match mask, args with
  | true :: ms, .var v :: as =>
    addMaskedVarsIfClean ms as keep (if keep.contains v then IxCC.Src.NatSet.insert acc v else acc)
  | _ :: ms, _ :: as => addMaskedVarsIfClean ms as keep acc
  | _, _ => acc

mutual
private def collectMutEntryArgsClean (selfFn : IxCC.Fir.FunId) (selfMut : IxCC.Src.NatMap (List Bool))
    (jMut : IxCC.Src.NatMap (List Bool)) (activeRec projVars projAlias : VSet) (acc : VSet) :
    IxCC.Fir.Code → VSet
  | .bind x (.call g args) k =>
    let acc1 :=
      if g == selfFn then addMaskedVarsIfClean (selfMut.getD g []) args projAlias acc
      else addMaskedVarsClean (selfMut.getD g []) args acc
    collectMutEntryArgsClean selfFn selfMut jMut activeRec
      (VSet.eraseP projVars x) (VSet.eraseP projAlias x) acc1 k
  | .bind x (.proj _ _ _) k =>
    collectMutEntryArgsClean selfFn selfMut jMut activeRec
      (IxCC.Src.NatSet.insert projVars x) (VSet.eraseP projAlias x) acc k
  | .bind x (.arg (.var y)) k =>
    let pv' := if projVars.contains y then IxCC.Src.NatSet.insert projVars x else VSet.eraseP projVars x
    let pa' := if projVars.contains y then IxCC.Src.NatSet.insert projAlias x else VSet.eraseP projAlias x
    collectMutEntryArgsClean selfFn selfMut jMut activeRec pv' pa' acc k
  | .bind x _ k =>
    collectMutEntryArgsClean selfFn selfMut jMut activeRec
      (VSet.eraseP projVars x) (VSet.eraseP projAlias x) acc k
  | .jp j ps rec body k =>
    let jMut1 :=
      if rec then
        let mb := IxCC.Own.Plain.PreLoopAlias.mutVarsCode selfMut .leaf body
        jMut.insert j (ps.map fun p => mb.contains p)
      else jMut
    let active1 := if rec then IxCC.Src.NatSet.insert activeRec j else activeRec
    let pvB := ps.foldl (fun s p => VSet.eraseP s p) projVars
    let paB := ps.foldl (fun s p => VSet.eraseP s p) projAlias
    let acc1 := collectMutEntryArgsClean selfFn selfMut jMut1 active1 pvB paB acc body
    collectMutEntryArgsClean selfFn selfMut jMut1 activeRec projVars projAlias acc1 k
  | .jmp j args =>
    if activeRec.contains j then acc
    else addMaskedVarsClean (jMut.getD j []) args acc
  | .case _ alts d =>
    let acc1 := collectMutEntryArgsAltsClean selfFn selfMut jMut activeRec projVars projAlias acc alts
    collectMutEntryArgsOptClean selfFn selfMut jMut activeRec projVars projAlias acc1 d
  | .tcall g args =>
    if g == selfFn then addMaskedVarsIfClean (selfMut.getD g []) args projAlias acc
    else addMaskedVarsClean (selfMut.getD g []) args acc
  | .ret _ | .trap => acc

private def collectMutEntryArgsAltsClean (selfFn : IxCC.Fir.FunId)
    (selfMut : IxCC.Src.NatMap (List Bool)) (jMut : IxCC.Src.NatMap (List Bool))
    (activeRec projVars projAlias : VSet) (acc : VSet) : List IxCC.Fir.Alt → VSet
  | [] => acc
  | .mk _ b :: rest =>
    collectMutEntryArgsAltsClean selfFn selfMut jMut activeRec projVars projAlias
      (collectMutEntryArgsClean selfFn selfMut jMut activeRec projVars projAlias acc b) rest

private def collectMutEntryArgsOptClean (selfFn : IxCC.Fir.FunId)
    (selfMut : IxCC.Src.NatMap (List Bool)) (jMut : IxCC.Src.NatMap (List Bool))
    (activeRec projVars projAlias : VSet) (acc : VSet) : Option IxCC.Fir.Code → VSet
  | none => acc
  | some c => collectMutEntryArgsClean selfFn selfMut jMut activeRec projVars projAlias acc c
end

mutual
private def collectAliasEnsureClean (fs : IxCC.Fir.Shape.FunShapes) (mutArgs : VSet) (acc : VSet) :
    IxCC.Fir.Code → VSet
  | .bind x (.arg (.var y)) k =>
    let acc1 := if mutArgs.contains x && sameArrShapeClean fs x y then IxCC.Src.NatSet.insert acc x else acc
    collectAliasEnsureClean fs mutArgs acc1 k
  | .bind _ _ k => collectAliasEnsureClean fs mutArgs acc k
  | .jp _ _ _ body k =>
    collectAliasEnsureClean fs mutArgs (collectAliasEnsureClean fs mutArgs acc body) k
  | .case _ alts d =>
    collectAliasEnsureOptClean fs mutArgs (collectAliasEnsureAltsClean fs mutArgs acc alts) d
  | .jmp .. | .ret _ | .tcall .. | .trap => acc

private def collectAliasEnsureAltsClean (fs : IxCC.Fir.Shape.FunShapes) (mutArgs : VSet)
    (acc : VSet) : List IxCC.Fir.Alt → VSet
  | [] => acc
  | .mk _ b :: rest =>
    collectAliasEnsureAltsClean fs mutArgs (collectAliasEnsureClean fs mutArgs acc b) rest

private def collectAliasEnsureOptClean (fs : IxCC.Fir.Shape.FunShapes) (mutArgs : VSet)
    (acc : VSet) : Option IxCC.Fir.Code → VSet
  | none => acc
  | some c => collectAliasEnsureClean fs mutArgs acc c
end

/-- `Own.Plain.Live.collectEnsureVars` reusing the already-certified `ShapeCert` from
`BoxedShapeOut` directly (zero `Fir.ShapeInfer` import!). -/
private def collectEnsureVarsFromCert (F : IxCC.Fir.Program) (cert : IxCC.Fir.Shape.ShapeCert) :
    IxCC.Src.NatMap VSet :=
  if !IxCC.Own.Plain.ctor0Valid F.ctors (IxCC.Fir.arrInfo 0) then .leaf
  else
    let selfMut := IxCC.Own.Plain.PreLoopAlias.programMutMasks F
    IxCC.Own.Plain.Live.mapWithKeyAux (fun f fd =>
      let mutArgs := collectMutEntryArgsClean f selfMut .leaf .leaf .leaf .leaf .leaf fd.body
      collectAliasEnsureClean (cert.fn f) mutArgs .leaf fd.body) 0 1 F.funs

private def tryOwnCandidate (fir : IxCC.Fir.Program) (useCells : Bool) (tag : String)
    (bodies : IxCC.Src.NatMap IxCC.Own.Plain.Code)
    (borrows : IxCC.Own.Plain.BorrowSigs)
    (uniqs : IxCC.Own.Plain.UniqSigs) :
    Option (String × IxCC.Cfg.Rc.Program × IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets × IxCC.Own.Plain.BorrowSigs) :=
  let sigs := IxCC.Own.Plain.ownSigs fir bodies borrows uniqs useCells
  if !IxCC.Own.Plain.checkOwnedJ fir bodies borrows uniqs useCells sigs then none
  else if useCells && !IxCC.Cfg.Rc.noNatCtor fir bodies then none
  else if !IxCC.Cfg.Rc.programNames fir bodies || !IxCC.Cfg.Rc.sourceDense fir then none
  else
    match IxCC.Cfg.Rc.generate fir bodies with
    | none => none
    | some rcProg =>
      let uniqSets := IxCC.Cfg.Rc.DropUniq.collectAll fir bodies borrows uniqs sigs
      some (tag, rcProg, uniqSets, borrows)

private def liveMapArrDyn (F : IxCC.Fir.Program) (cert : IxCC.Fir.Shape.ShapeCert) (useCells : Bool) :
    IxCC.Src.NatMap IxCC.Own.Plain.Code × IxCC.Own.Plain.BorrowSigs × IxCC.Own.Plain.UniqSigs :=
  let borrows := IxCC.Own.Plain.Live.inferBorrowsWith F false useCells
  let annotatedPairs : IxCC.Src.NatMap (IxCC.Own.Plain.Live.ACode × IxCC.Own.Plain.Live.VSet) :=
    F.funs.map fun fd => IxCC.Own.Plain.Live.annotate .leaf fd.body
  let annotatedBodies : IxCC.Src.NatMap IxCC.Own.Plain.Live.ACode := annotatedPairs.map (·.1)
  let ensureMap0 := collectEnsureVarsFromCert F cert
  let (uniqs0, jMaps0) := IxCC.Own.Plain.Live.inferUniqsWithJ F borrows annotatedBodies
    true ensureMap0 useCells
  let ensureMap := IxCC.Own.Plain.Live.pruneEnsureMap F borrows annotatedBodies
    uniqs0 jMaps0 ensureMap0 useCells
  let uniqs := IxCC.Own.Plain.Live.inferUniqs F borrows annotatedBodies true ensureMap useCells
  let succ := if useCells then F.known.natSucc else none
  let bodies := IxCC.Own.Plain.Live.mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (IxCC.Own.Plain.Live.annotate .leaf fd.body)
    let bs := borrows.getD f []
    IxCC.Own.Plain.Live.liveBodyWithAnnotated borrows bs (fd.params.map (·.1)) ab lb
      (ensureMap.getD f .leaf) (natCells := useCells) (succ := succ)) 0 1 F.funs
  (bodies, borrows, uniqs)

private def liveMapWithArrDyn (F : IxCC.Fir.Program) (useCells : Bool) :
    IxCC.Src.NatMap IxCC.Own.Plain.Code × IxCC.Own.Plain.BorrowSigs :=
  let borrows := IxCC.Own.Plain.Live.inferBorrowsWith F false useCells
  let succ := if useCells then F.known.natSucc else none
  let bodies := IxCC.Own.Plain.Live.mapWithKeyAux (fun f fd =>
    IxCC.Own.Plain.Live.liveBodyWith borrows (borrows.getD f []) (fd.params.map (·.1)) fd.body
      (natCells := useCells) (succ := succ)) 0 1 F.funs
  (bodies, borrows)

private def selectFallbackOwn (fir : IxCC.Fir.Program) (cert : IxCC.Fir.Shape.ShapeCert)
    (useCells : Bool) :
    Option (String × IxCC.Cfg.Rc.Program × IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets × IxCC.Own.Plain.BorrowSigs) :=
  let (b1, br1, u1) := liveMapArrDyn fir cert useCells
  match tryOwnCandidate fir useCells (if useCells then "arrCells" else "arr") b1 br1 u1 with
  | some res => some res
  | none =>
    let (b2, br2) := liveMapWithArrDyn fir useCells
    match tryOwnCandidate fir useCells (if useCells then "withArrCells" else "withArr") b2 br2 .leaf with
    | some res => some res
    | none =>
      let succ := if useCells then fir.known.natSucc else none
      let b3 := fir.funs.map fun (fd : IxCC.Fir.Fun) =>
        IxCC.Own.Plain.Live.liveBodyWith .leaf [] (fd.params.map (·.1)) fd.body
          (natCells := useCells) (succ := succ)
      match tryOwnCandidate fir useCells "arrLive" b3 .leaf .leaf with
      | some res => some res
      | none =>
        let b4 := IxCC.Own.Plain.Live.liveMap fir useCells
        tryOwnCandidate fir useCells "live" b4 .leaf .leaf

private def handleOwnPlanArr (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeBoxedShapeOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let fir := inp.fir
    let useCells := inp.useCells
    if totalParams fir > IxCC.Anf.maxParamTotal then
      .error (1, "own: total parameter count exceeds budget")
    else
      match selectFallbackOwn fir inp.arrL.cert useCells with
      | none => .error (1, "own: all ownership candidates refused")
      | some (tag, rcProg, uniqSets, borrows) =>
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
        .ok (s!"ownPlanArr({tag}): funs={rcProg.base.size} cells={useCells} wire={payload.size}B", payload)

def stageOwnPlanArrRun (req : ByteArray) : ByteArray :=
  match handleOwnPlanArr req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageOwnPlanArr
