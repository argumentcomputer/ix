import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.CfgCodec
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.RtLowerClean
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.PtrEq
import IxCC.Cfg.Rc.NatCells
import IxCC.Lir.Gc

/-!
# Self-Hosted Compiler Stage: Runtime Lowering, `PtrEq`, `ArrayInline`, & LIR Compaction (`CfgOut` → `LowerOut`)

100% pure, `StateT`-free, `ShapeInfer`-free, `Own.Plain`-free, linear-time `O(V + E)` stage running:
- Precomputed `InlineCtx` & dense array `RawTables` / `CellTables` (zero repeated `l.ctors.length`
  or `fd.blocks[b]?` list scans)
- First-order `RtLowerClean.functionsCells` (Counted-Cells) / `RtLowerClean.functions` (Plain-RC)
- `PtrEq.instrumentFuncs` (certified reflexive equality `ptrEq` entry/loop prologues)
- Linear-time first-order `finishProgramClean` (inlined RC `inc`/`dec`/`alloc`, static-kind array
  fast paths, fused `reset`/`reuse`, and `O(1)` `FastDecArr.install`) before `O(V + E)`
  `RtLowerClean.splitCriticalEdgesProgramClean`
- `NatCells.wrapRoots`, `Public.dropWrapper`, and single-pass `O(V + E)` fail-closed LIR
  well-formedness verification (`checkProgramWithDropClean`: shape, reachability, unique SSA
  definitions, Cooper–Harvey–Kennedy immediate dominators, Euler-tour `(tin, tout)` with
  independent `O(V + E)` dominator-tree soundness check, zero Big-Nats)
- `Lir.Gc.compactExports` + single-`invertMap` `O(1)` `arrClobbersFast` (`allowRbp := true`)
  and `ArgRep`s materialized into `LowerOut`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageRtLir

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.CfgCodec
open IxCC.Bootstrap.SelfHost.LirCodec
open IxCC.Rt.Rc.Array (ElemKind)
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores mkShellStores mkDeadLoads mkDeadDecs
  argsContainVReg)
open IxCC.Cfg.Rc.ArrayInline (ArrSite ArrReuseSite ArrReusePair siteExtra reuseSiteExtra
  reusePairExtra elemAddrK elemAddr idxDecodeRev)

/-! ## Section 1: Precomputed `O(1)` Layout Context (`InlineCtx`) -/

private structure InlineCtx where
  sourceCount   : Nat
  ctorsArr      : Array IxCC.Lam.CtorInfo
  ctorLayouts   : Array (Option (Nat × IxCC.Rt.Rc.CellLayout × Nat))
  numCtors      : Nat
  incWrapper    : Nat
  decWrapper    : Nat
  allocBase     : Nat
  allocEnd      : Nat
  incProc       : Nat
  decProc       : Nat
  allocProcBase : Nat
  allocProcEnd  : Nat
  init          : Nat
  arrBase       : Nat
  arrReuseBase  : Nat
  resetBase     : Nat
  resetUBase    : Nat
  reuseBase     : Nat
  reuseUBase    : Nat
  reuseUEnd     : Nat

private def buildCtorLayouts (arr : Array IxCC.Lam.CtorInfo) :
    Nat → Nat → Array (Option (Nat × IxCC.Rt.Rc.CellLayout × Nat)) →
    Array (Option (Nat × IxCC.Rt.Rc.CellLayout × Nat))
  | 0, _, out => out
  | rem + 1, i, out =>
      if h : i < arr.size then
        let c := arr[i]
        let lay := IxCC.Rt.Rc.CellLayout.ofFields c.arity c.tag
        let entry :=
          match lay.cls? with
          | some cls => if lay.ok then some (c.arity, lay, cls) else none
          | none => none
        buildCtorLayouts arr rem (i + 1) (out.push entry)
      else out

private def mkInlineCtx (l : IxCC.Cfg.Rc.Native.Layout) : InlineCtx :=
  let ctorsArr := l.ctors.toArray
  let numCtors := ctorsArr.size
  let ctorLayouts := buildCtorLayouts ctorsArr numCtors 0 (Array.mkEmpty numCtors)
  let sourceCount := l.sourceCount
  let incWrapper := sourceCount
  let decWrapper := sourceCount + 1
  let allocBase := sourceCount + 2
  let allocEnd := allocBase + numCtors
  let incProc := allocEnd
  let decProc := incProc + 1
  let allocProcBase := incProc + 2
  let allocProcEnd := allocProcBase + numCtors
  let init := allocProcEnd
  let arrBase := init + 3
  let arrReuseBase := arrBase + 128
  let resetBase := arrReuseBase + 1
  let resetUBase := resetBase + numCtors
  let reuseBase := resetUBase + numCtors
  let reuseUBase := reuseBase + numCtors
  let reuseUEnd := reuseUBase + numCtors
  { sourceCount, ctorsArr, ctorLayouts, numCtors
    incWrapper, decWrapper, allocBase, allocEnd
    incProc, decProc, allocProcBase, allocProcEnd
    init, arrBase, arrReuseBase
    resetBase, resetUBase, reuseBase, reuseUBase, reuseUEnd }

private def runtimeParamWidthsFast (c : InlineCtx) (g : IxCC.Lir.FunId) :
    List (Option IxCC.Src.Width) :=
  let pbase := c.arrBase + 67
  if pbase ≤ g && g < pbase + 40 then
    let rel := g - pbase
    let pw : IxCC.Src.Width := match rel / 10 with
      | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16
    match rel % 10 with
    | 0 => [some .w64, some pw]
    | 1 => [none, some .w64]
    | 2 => [none, some .w64, some pw]
    | 3 => [none, some pw]
    | 4 => [none]
    | 5 => [none, none]
    | 6 => [none, some .w64, some .w64]
    | 7 => [none, some .w64, none, some .w64, some .w64]
    | 8 => [none]
    | _ => [none]
  else if c.arrBase + 122 ≤ g && g < c.arrBase + 126 then
    [none, some (match g - (c.arrBase + 122) with
      | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16)]
  else
    let ubase := c.arrBase + 107
    if ubase + 1 ≤ g && g < ubase + 5 then
      match g - ubase with
      | 1 => [none, some .w64, some .w8]
      | 2 => [none, some .w64, some .w32]
      | 3 => [none, some .w64, some .w64]
      | _ => [none, some .w64, some .w16]
    else []

private def runtimeRetWidthFast (c : InlineCtx) (g : IxCC.Lir.FunId) :
    Option IxCC.Src.Width :=
  let pbase := c.arrBase + 67
  if pbase ≤ g && g < pbase + 40 then
    let rel := g - pbase
    if rel % 10 == 1 then
      some (match rel / 10 with | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16)
    else none
  else none

private def runtimeSatParamsFast (c : InlineCtx) (g : IxCC.Lir.FunId) : List Bool :=
  let pbase := c.arrBase + 67
  if pbase ≤ g && g < pbase + 40 then
    match (g - pbase) % 10 with
    | 0 => [true, false]
    | 1 => [false, true]
    | 2 => [false, true, false]
    | 6 => [false, true, true]
    | 7 => [false, true, false, true, true]
    | _ => []
  else
    let ubase := c.arrBase + 107
    if ubase + 1 ≤ g && g < ubase + 5 then [false, true, false]
    else []

private def arrClobbersFast (c : InlineCtx) (defaultClobbers : List IxCC.X86.GPR)
    (fn : IxCC.Lir.FunId) : List IxCC.X86.GPR :=
  if fn < c.sourceCount then defaultClobbers
  else
    let b := c.arrBase
    if fn == b + 0 then [.rax, .rcx, .rdx, .rsi, .rdi]
    else if fn == b + 1 then [.rax, .rcx, .rdx, .rsi]
    else if fn == b + 5 then [.rax]
    else if fn == b + 6 then [.rax, .rcx, .rdx]
    else if fn == b + 13 then [.rax, .rcx, .rdx]
    else if fn == b + 29 then [.rax, .rcx, .rdx]
    else if fn == b + 39 then [.rax, .rcx, .rdx]
    else if fn == b + 15 then [.rax]
    else if fn == b + 17 then [.rax, .rcx, .r11]
    else if fn == c.incWrapper then [.rax, .r11]
    else if fn == c.decWrapper then [.rax, .rcx, .rdx, .rsi, .rdi, .r11]
    else if fn == c.incProc then [.rax]
    else if fn == c.decProc then [.rax, .rcx, .rdx, .rsi, .rdi]
    else if c.allocProcBase ≤ fn && fn < c.allocProcEnd then [.rax, .rcx, .rdx]
    else if c.allocBase ≤ fn && fn < c.allocEnd then
      let idx := fn - c.allocBase
      if h : idx < c.ctorsArr.size then
        let ar := c.ctorsArr[idx].arity
        if ar ≤ 2 then [.rax, .rcx, .rdx, .r11]
        else if ar == 3 then [.rax, .rcx, .rdx, .r8, .r11]
        else if ar == 4 then [.rax, .rcx, .rdx, .r8, .r9, .r11]
        else if ar == 5 then [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]
        else defaultClobbers
      else defaultClobbers
    else defaultClobbers

/-! ## Section 2: Dense Precomputed `RawTables` / `CellTables` -/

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

private def denseMapToArray {α : Type} (n : Nat) (d : α) (m : IxCC.Src.NatMap α) :
    Nat → Nat → Array α → Array α
  | 0, _, out => out
  | rem + 1, i, out =>
      denseMapToArray n d m rem (i + 1) (out.push (m.getD i d))

private def denseOptMapToArray {α : Type} (n : Nat) (m : IxCC.Src.NatMap α) :
    Nat → Nat → Array (Option α) → Array (Option α)
  | 0, _, out => out
  | rem + 1, i, out =>
      denseOptMapToArray n m rem (i + 1) (out.push (m.get? i))

private def blockParamWidthsList (vw : IxCC.Src.NatMap IxCC.Src.Width) :
    List (IxCC.Fir.Var × IxCC.Own.PSig) → List (Option IxCC.Src.Width)
  | [] => []
  | p :: rest => vw.get? p.1 :: blockParamWidthsList vw rest

private def buildFunParamWidths (vw : IxCC.Src.NatMap IxCC.Src.Width) :
    List IxCC.Cfg.Block → Array (List (Option IxCC.Src.Width)) →
    Array (List (Option IxCC.Src.Width))
  | [], out => out
  | blk :: rest, out =>
      buildFunParamWidths vw rest (out.push (blockParamWidthsList vw blk.params))

private def buildAllParamWidths (consumed : IxCC.Cfg.Program)
    (varsArr : Array (IxCC.Src.NatMap IxCC.Src.Width)) :
    Nat → Nat → Array (Array (List (Option IxCC.Src.Width))) →
    Array (Array (List (Option IxCC.Src.Width)))
  | 0, _, out => out
  | rem + 1, g, out =>
      let entry :=
        match consumed.fun? g with
        | none => #[]
        | some fd =>
            let vw := if h : g < varsArr.size then varsArr[g] else .leaf
            buildFunParamWidths vw fd.blocks (Array.mkEmpty fd.blocks.length)
      buildAllParamWidths consumed varsArr rem (g + 1) (out.push entry)

private def collectMulCapsBody (m : IxCC.Src.NatMap IxCC.Lir.Word) :
    List IxCC.Cfg.Instr → IxCC.Src.NatMap IxCC.Lir.Word
  | i :: j :: rest =>
      let m' :=
        match i, j with
        | .bind y (.fir (.prim .natMul as)), .bind _ (.fir (.prim .natAdd bs)) =>
            if (m.get? y).isSome then m
            else
              match IxCC.Rt.LowerRaw.mulLitFactor? as, IxCC.Rt.LowerRaw.addLitTo? y bs with
              | some k, some cv => m.insert y (IxCC.Rt.LowerRaw.sumCap k cv)
              | _, _ => m
        | _, _ => m
      collectMulCapsBody m' (j :: rest)
  | _ => m

private def collectMulCapsBlocks (m : IxCC.Src.NatMap IxCC.Lir.Word) :
    List IxCC.Cfg.Block → IxCC.Src.NatMap IxCC.Lir.Word
  | [] => m
  | blk :: rest => collectMulCapsBlocks (collectMulCapsBody m blk.body) rest

private def buildMulCapsArr (consumed : IxCC.Cfg.Program) :
    Nat → Nat → Array (IxCC.Src.NatMap IxCC.Lir.Word) →
    Array (IxCC.Src.NatMap IxCC.Lir.Word)
  | 0, _, out => out
  | rem + 1, f, out =>
      let m :=
        match consumed.fun? f with
        | none => .leaf
        | some fd => collectMulCapsBlocks .leaf fd.blocks
      buildMulCapsArr consumed rem (f + 1) (out.push m)

private def buildImmArr (consumed : IxCC.Cfg.Program)
    (varsArr : Array (IxCC.Src.NatMap IxCC.Src.Width))
    (wrapSizeId : Option IxCC.Lir.FunId) :
    Nat → Nat → Array IxCC.Src.NatSet → Array IxCC.Src.NatSet
  | 0, _, out => out
  | rem + 1, f, out =>
      let s :=
        match consumed.fun? f with
        | none => .leaf
        | some fd =>
            let vw := if h : f < varsArr.size then varsArr[f] else .leaf
            IxCC.Rt.NatCells.immVarsOf (fun x => vw.get? x) fd wrapSizeId
      buildImmArr consumed varsArr wrapSizeId rem (f + 1) (out.push s)

private def buildRawTablesFromMaps (c : InlineCtx) (consumed : IxCC.Cfg.Program)
    (varsArr : Array (IxCC.Src.NatMap IxCC.Src.Width))
    (retsArr : Array (Option IxCC.Src.Width))
    (chkArr : Array IxCC.Src.NatSet) : IxCC.Rt.LowerRaw.RawTables :=
  let paramWidthsArr := buildAllParamWidths consumed varsArr c.sourceCount 0 (Array.mkEmpty c.sourceCount)
  let mulCapArr := buildMulCapsArr consumed c.sourceCount 0 (Array.mkEmpty c.sourceCount)
  { base := { IxCC.Rt.Lower.tables consumed with natPow := c.init + 1, natGcd := c.init + 2 }
    varWidth := fun f x =>
      if h : f < varsArr.size then varsArr[f].get? x else none
    checkedVar := fun f x =>
      if h : f < chkArr.size then chkArr[f].contains x else false
    mulCap := fun f x =>
      if h : f < mulCapArr.size then mulCapArr[f].get? x else none
    paramWidths := fun g b =>
      if g < c.sourceCount then
        if h1 : g < paramWidthsArr.size then
          let bs := paramWidthsArr[g]
          if h2 : b < bs.size then bs[b] else []
        else []
      else runtimeParamWidthsFast c g
    retWidth := fun g =>
      if g < c.sourceCount then
        if h : g < retsArr.size then retsArr[g] else none
      else runtimeRetWidthFast c g }

private def buildCellTablesFromMaps (c : InlineCtx) (consumed : IxCC.Cfg.Program)
    (R : IxCC.Rt.LowerRaw.RawTables) (slow : IxCC.Rt.NatCells.NatSlow)
    (varsArr : Array (IxCC.Src.NatMap IxCC.Src.Width))
    (b64Arr b63Arr : Array IxCC.Src.NatSet) : IxCC.Rt.NatCells.CellTables :=
  let sizeId := some (c.arrBase + 17)
  let immArr := buildImmArr consumed varsArr sizeId c.sourceCount 0 (Array.mkEmpty c.sourceCount)
  { R with
    slow
    immVar := fun f x =>
      if h : f < immArr.size then immArr[f].contains x else false
    leafAlloc := some (c.arrBase + 47)
    below64 := fun f x =>
      if h : f < b64Arr.size then b64Arr[f].contains x else false
    below63 := fun f x =>
      if h : f < b63Arr.size then b63Arr[f].contains x else false
    satParams := fun g =>
      if g < c.sourceCount then [] else runtimeSatParamsFast c g
    wrapSizeId := sizeId }

/-! ## Section 3: Linear-Time First-Order `ArrayInline` & `FastDecArr` (`finishProgramClean`) -/

private def freshBaseBlocks (blocks : Array IxCC.Lir.Block) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
      if h : i < blocks.size then
        freshBaseBlocks blocks rem (i + 1) (IxCC.Cfg.Rc.Inline.blockMax blocks[i] acc)
      else acc

private def freshBaseClean (F : IxCC.Lir.Func) : Nat :=
  let m0 := IxCC.Cfg.Rc.Inline.maxList F.params 0
  freshBaseBlocks F.blocks F.blocks.size 0 m0 + 1

private def elemKindOfIdx : Nat → ElemKind
  | 0 => .boxed
  | 1 => .packed .w8
  | 2 => .packed .w32
  | 3 => .packed .w64
  | _ => .packed .w16

private def packedWidthOfIdx : Nat → IxCC.X86.Width
  | 0 => .w8
  | 1 => .w32
  | 2 => .w64
  | _ => .w16

private def opsSetIdFast (c : InlineCtx) : ElemKind → IxCC.Lir.FunId
  | .boxed => c.arrBase + 7
  | .packed .w8 => c.arrBase + 30
  | .packed .w32 => c.arrBase + 40
  | .packed .w64 => c.arrBase + 50
  | .packed .w16 => c.arrBase + 60

private def wrapPushIdFast (c : InlineCtx) : ElemKind → IxCC.Lir.FunId
  | .boxed => c.arrBase + 20
  | .packed .w8 => c.arrBase + 70
  | .packed .w32 => c.arrBase + 80
  | .packed .w64 => c.arrBase + 90
  | .packed .w16 => c.arrBase + 100

private def ensureUniqIdFast (c : InlineCtx) : ElemKind → IxCC.Lir.FunId
  | .boxed => c.arrBase + 112
  | .packed .w8 => c.arrBase + 113
  | .packed .w32 => c.arrBase + 114
  | .packed .w64 => c.arrBase + 115
  | .packed .w16 => c.arrBase + 116

private def pushUniqWrapIdFast (c : InlineCtx) : IxCC.X86.Width → IxCC.Lir.FunId
  | .w8 => c.arrBase + 122
  | .w32 => c.arrBase + 123
  | .w64 => c.arrBase + 124
  | .w16 => c.arrBase + 125

/-- `O(1)` classifier matching `IxCC.Cfg.Rc.ArrayInline.classify` exactly (zero `l.ctors.length`). -/
private def classifyCoreFast (c : InlineCtx) (s : IxCC.Lir.Stmt) : Option ArrSite :=
  match s with
  | .call [dst] f as =>
      if f < c.sourceCount then none
      else if f == c.incWrapper then
        match as with
        | [.v x, .imm _] => some (.inc dst x)
        | _ => none
      else if f == c.decWrapper then
        match as with
        | [.v x] => some (.dec dst x)
        | _ => none
      else if f < c.allocEnd then
        let idx := f - c.allocBase
        if h : idx < c.ctorLayouts.size then
          match c.ctorLayouts[idx] with
          | some (arity, lay, cls) =>
              if as.length == arity && !argsContainVReg dst as then
                some (.alloc dst idx lay cls as)
              else none
          | none => none
        else none
      else if f < c.arrBase || f ≥ c.arrReuseBase then none
      else
        let rel := f - c.arrBase
        if rel == 15 then
          match as with
          | [cap] => some (.arrEmpty dst cap)
          | _ => none
        else if rel == 17 then
          match as with
          | [.v arr] => some (.arrSize dst arr)
          | _ => none
        else if rel == 18 then
          match as with
          | [.v arr, idx] => some (.arrGet dst arr idx .boxed)
          | _ => none
        else if rel == 19 then
          match as with
          | [.v arr, idx, val] => some (.arrSet dst arr idx val .boxed)
          | _ => none
        else if rel == 20 then
          match as with
          | [.v arr, val] => some (.arrPush dst arr val .boxed)
          | _ => none
        else if 67 ≤ rel && rel < 107 then
          let prel := rel - 67
          let k : ElemKind := .packed (packedWidthOfIdx (prel / 10))
          match prel % 10 with
          | 1 =>
              match as with
              | [.v arr, idx] => some (.arrGet dst arr idx k)
              | _ => none
          | 2 =>
              match as with
              | [.v arr, idx, val] => some (.arrSet dst arr idx val k)
              | _ => none
          | 3 =>
              match as with
              | [.v arr, val] => some (.arrPush dst arr val k)
              | _ => none
          | _ => none
        else if 107 ≤ rel && rel < 112 then
          let k := elemKindOfIdx (rel - 107)
          match as with
          | [.v arr, idx, val] => some (.arrSetUniq dst arr idx val k)
          | _ => none
        else if 112 ≤ rel && rel < 117 then
          let k := elemKindOfIdx (rel - 112)
          match as with
          | [.v src] => some (.arrEnsureUniq dst src k)
          | _ => none
        else if 122 ≤ rel && rel < 126 then
          let pw := packedWidthOfIdx (rel - 122)
          match as with
          | [.v arr, val] => some (.arrPushUniq dst arr val pw)
          | _ => none
        else none
  | _ => none

private def scanCoreStmts (c : InlineCtx) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → Nat → Bool → Nat × Bool
  | 0, _, extra, hit => (extra, hit)
  | rem + 1, i, extra, hit =>
      if h : i < body.size then
        match classifyCoreFast c body[i] with
        | none => scanCoreStmts c body rem (i + 1) extra hit
        | some site => scanCoreStmts c body rem (i + 1) (extra + siteExtra site) true
      else (extra, hit)

private def buildCoreLabelTable (c : InlineCtx) (blocks : Array IxCC.Lir.Block) :
    Nat → Nat → Nat → Bool → Array Nat → Array Nat × Nat × Bool
  | 0, _, cur, hit, tbl => (tbl, cur - blocks.size, hit)
  | rem + 1, b, cur, hit, tbl =>
      if h : b < blocks.size then
        let body := blocks[b].body
        let (ex, hit') := scanCoreStmts c body body.size 0 0 hit
        let next := cur + 1 + ex
        buildCoreLabelTable c blocks rem (b + 1) next hit' (tbl.push next)
      else (tbl, cur - blocks.size, hit)

private def relabelLabelFast (tbl : Array Nat) (n totalExtra : Nat) (i : IxCC.Lir.Label) :
    IxCC.Lir.Label :=
  if i ≤ n then
    if h : i < tbl.size then tbl[i] else 0
  else i + totalExtra

private def relabelEdgeFast (tbl : Array Nat) (n totalExtra : Nat) (e : IxCC.Lir.Edge) :
    IxCC.Lir.Edge :=
  { e with target := relabelLabelFast tbl n totalExtra e.target }

private def relabelTermFast (tbl : Array Nat) (n totalExtra : Nat) :
    IxCC.Lir.Term → IxCC.Lir.Term
  | .jump e => .jump (relabelEdgeFast tbl n totalExtra e)
  | .br cd w a b t f =>
      .br cd w a b (relabelEdgeFast tbl n totalExtra t) (relabelEdgeFast tbl n totalExtra f)
  | .brOvf o x a b ok ovf =>
      .brOvf o x a b (relabelEdgeFast tbl n totalExtra ok) (relabelEdgeFast tbl n totalExtra ovf)
  | .ret as => .ret as
  | .tail g as => .tail g as
  | .fail r => .fail r
  | .trap => .trap

private def pushBlockList (out : Array IxCC.Lir.Block) :
    List IxCC.Lir.Block → Array IxCC.Lir.Block
  | [] => out
  | b :: rest => pushBlockList (out.push b) rest

private def stepCoreFast (c : InlineCtx) (cold : Bool) (s : IxCC.Lir.Stmt)
    (cur : IxCC.Lir.Label) (nextTmp : IxCC.Lir.VReg) (params : List IxCC.Lir.VReg)
    (acc : List IxCC.Lir.Stmt) (out : Array IxCC.Lir.Block) :
    Array IxCC.Lir.Block × IxCC.Lir.Label × IxCC.Lir.VReg × List IxCC.Lir.VReg × List IxCC.Lir.Stmt :=
  match classifyCoreFast c s with
  | none => (out, cur, nextTmp, params, s :: acc)
  | some (.inc dst x) =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let joinLbl := cur + 5
      let maxMinus1 := UInt64.ofNat (IxCC.Rt.Rc.maxCount - 1)
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
          term := .br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .eq .w32 (.v t0) (.imm maxMinus1) ⟨cur + 4, []⟩ ⟨cur + 3, []⟩
          cold }
      let b3 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t1 (.bin .add .w32 (.v t0) (.imm 1)),
            IxCC.Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
          term := .jump ⟨joinLbl, []⟩
          cold }
      let b4 : IxCC.Lir.Block :=
        { body := #[]
          term := .fail .heap
          cold := true }
      let out' := ((((out.push b0).push b1).push b2).push b3).push b4
      (out', joinLbl, nextTmp + 2, [], [IxCC.Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.dec dst x) =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let joinLbl := cur + 5
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
          term := .br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 4, []⟩ ⟨cur + 3, []⟩
          cold }
      let b3 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t1 (.bin .sub .w32 (.v t0) (.imm 1)),
            IxCC.Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
          term := .jump ⟨joinLbl, []⟩
          cold }
      let b4 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.call [] c.decProc [.v x]]
          term := .jump ⟨joinLbl, []⟩
          cold := true }
      let out' := ((((out.push b0).push b1).push b2).push b3).push b4
      (out', joinLbl, nextTmp + 2, [], [IxCC.Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.alloc dst _ lay cls args) =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let t2 := nextTmp + 2
      let t3 := nextTmp + 3
      let t4 := nextTmp + 4
      let pubLbl := cur + 6
      let headOff := Int.ofNat (8 * cls)
      let bytes := UInt64.ofNat (IxCC.Rt.Rc.classBytes cls)
      let hdr := IxCC.Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
      let b0 : IxCC.Lir.Block :=
        { params
          body := (IxCC.Lir.Stmt.assign t0 (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray
          term := .br .eq .w64 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr t0)),
            IxCC.Lir.Stmt.store .w64 (ctxAddr headOff) (.v t1)]
          term := .jump ⟨pubLbl, [.v t0]⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr IxCC.Rt.bumpOff)),
            IxCC.Lir.Stmt.assign t3 (.load .w64 .zero (ctxAddr IxCC.Rt.limitOff))]
          term := .brOvf .addC t4 (.v t2) (.imm bytes) ⟨cur + 3, []⟩ ⟨cur + 5, []⟩
          cold := true }
      let b3 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .ule .w64 (.v t4) (.v t3) ⟨cur + 4, []⟩ ⟨cur + 5, []⟩
          cold := true }
      let b4 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.store .w64 (ctxAddr IxCC.Rt.bumpOff) (.v t4)]
          term := .jump ⟨pubLbl, [.v t2]⟩
          cold := true }
      let b5 : IxCC.Lir.Block :=
        { body := #[]
          term := .fail .heap
          cold := true }
      let pubInit := IxCC.Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
      let out' := (((((out.push b0).push b1).push b2).push b3).push b4).push b5
      (out', pubLbl, nextTmp + 5, [dst], pubInit.reverse)
  | some (.arrEmpty dst cap) =>
      let t0 := nextTmp
      (out, cur, nextTmp + 1, params,
        IxCC.Lir.Stmt.assign dst (.arg (.imm 1)) :: IxCC.Lir.Stmt.assign t0 (.arg cap) :: acc)
  | some (.arrSize dst arr) =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let t2 := nextTmp + 2
      let joinLbl := cur + 2
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨joinLbl, [.imm 1]⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[
            IxCC.Lir.Stmt.assign t0 (.load .w64 .zero (cellAddr arr 8)),
            IxCC.Lir.Stmt.assign t1 (.bin .shl .w64 (.v t0) (.imm 1)),
            IxCC.Lir.Stmt.assign t2 (.bin .or .w64 (.v t1) (.imm 1))]
          term := .jump ⟨joinLbl, [.v t2]⟩
          cold }
      ((out.push b0).push b1, joinLbl, nextTmp + 3, [dst], [])
  | some (.arrGet dst arr idx k) =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let trapLbl := cur + 2
      let contLbl := cur + 3
      let b0 : IxCC.Lir.Block :=
        { params, body := (idxDecodeRev k t0 (nextTmp + 2) idx ++ acc).reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
          term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨contLbl, []⟩
          cold }
      let bTrap : IxCC.Lir.Block :=
        { body := #[]
          term := .trap
          cold := true }
      (((out.push b0).push b1).push bTrap, contLbl, nextTmp + 3, [],
        [IxCC.Lir.Stmt.assign dst (.load k.width .zero (elemAddrK k arr t0))])
  | some (.arrSet dst arr idx val k) =>
      let t0 := nextTmp
      let tVal := nextTmp + 1
      let tSz := nextTmp + 2
      let tRc := nextTmp + 3
      let idxStmts := idxDecodeRev k t0 (nextTmp + 7) idx
      if k.isBoxed then
        let tOld := nextTmp + 4
        let tRes := nextTmp + 5
        let tDrop := nextTmp + 6
        let slowLbl := cur + 5
        let trapLbl := cur + 6
        let joinLbl := cur + 7
        let b0 : IxCC.Lir.Block :=
          { params, body := (IxCC.Lir.Stmt.assign tVal (.arg val) :: (idxStmts ++ acc)).reverse.toArray
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
            cold }
        let b1 : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
            term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
            cold }
        let b2 : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
            term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
            cold }
        let bStore : IxCC.Lir.Block :=
          { body := #[
              IxCC.Lir.Stmt.assign tOld (.load .w64 .zero (elemAddr arr t0)),
              IxCC.Lir.Stmt.store .w64 (elemAddr arr t0) (.v tVal)]
            term := .br .tnz .w64 (.v tOld) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨cur + 4, []⟩
            cold }
        let bDec : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.call [] c.decProc [.v tOld]]
            term := .jump ⟨joinLbl, [.v arr]⟩
            cold := true }
        let bSlow : IxCC.Lir.Block :=
          { body := #[
              IxCC.Lir.Stmt.call [tRes, tDrop] (opsSetIdFast c .boxed) [.v arr, .v t0, .v tVal],
              IxCC.Lir.Stmt.call [] c.decProc [.v tDrop]]
            term := .jump ⟨joinLbl, [.v tRes]⟩
            cold := true }
        let bTrap : IxCC.Lir.Block :=
          { body := #[]
            term := .trap
            cold := true }
        let out' := ((((((out.push b0).push b1).push b2).push bStore).push bDec).push bSlow).push bTrap
        (out', joinLbl, nextTmp + 8, [dst], [])
      else
        let tRes := nextTmp + 4
        let slowLbl := cur + 4
        let trapLbl := cur + 5
        let joinLbl := cur + 6
        let b0 : IxCC.Lir.Block :=
          { params, body := (IxCC.Lir.Stmt.assign tVal (.arg val) :: (idxStmts ++ acc)).reverse.toArray
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
            cold }
        let b1 : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
            term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
            cold }
        let b2 : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
            term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
            cold }
        let bStore : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.store k.width (elemAddrK k arr t0) (.v tVal)]
            term := .jump ⟨joinLbl, [.v arr]⟩
            cold }
        let bSlow : IxCC.Lir.Block :=
          { body := #[IxCC.Lir.Stmt.call [tRes] (opsSetIdFast c k) [.v arr, .v t0, .v tVal]]
            term := .jump ⟨joinLbl, [.v tRes]⟩
            cold := true }
        let bTrap : IxCC.Lir.Block :=
          { body := #[]
            term := .trap
            cold := true }
        let out' := (((((out.push b0).push b1).push b2).push bStore).push bSlow).push bTrap
        (out', joinLbl, nextTmp + 5, [dst], [])
  | some (.arrPush dst arr val k) =>
      let tVal := nextTmp
      let tSz := nextTmp + 1
      let tCap := nextTmp + 2
      let tRc := nextTmp + 3
      let tNewSz := nextTmp + 4
      let tRes := nextTmp + 5
      let slowLbl := cur + 4
      let joinLbl := cur + 5
      let b0 : IxCC.Lir.Block :=
        { params
          body := (IxCC.Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[
            IxCC.Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
            IxCC.Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16)),
            IxCC.Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
          term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
          cold }
      let bStore : IxCC.Lir.Block :=
        { body := #[
            IxCC.Lir.Stmt.store k.width (elemAddrK k arr tSz) (.v tVal),
            IxCC.Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
            IxCC.Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
          term := .jump ⟨joinLbl, [.v arr]⟩
          cold }
      let bSlow : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.call [tRes] (wrapPushIdFast c k) [.v arr, .v tVal]]
          term := .jump ⟨joinLbl, [.v tRes]⟩
          cold := true }
      let out' := ((((out.push b0).push b1).push b2).push bStore).push bSlow
      (out', joinLbl, nextTmp + 6, [dst], [])
  | some (.arrSetUniq dst arr idx val k) =>
      let (pre, cur', nextTmp', params', acc') :=
        IxCC.Cfg.Rc.ArrayUniq.expandArrSetUniq c.decProc cold dst arr idx val k cur nextTmp params acc
      (pushBlockList out pre, cur', nextTmp', params', acc')
  | some (.arrEnsureUniq dst src k) =>
      let (pre, cur', nextTmp', params', acc') :=
        IxCC.Cfg.Rc.ArrayUniq.expandEnsureUniq cold dst src (ensureUniqIdFast c k) cur nextTmp params acc
      (pushBlockList out pre, cur', nextTmp', params', acc')
  | some (.arrPushUniq dst arr val pw) =>
      let k : ElemKind := .packed pw
      let tVal := nextTmp
      let tSz := nextTmp + 1
      let tCap := nextTmp + 2
      let tNewSz := nextTmp + 3
      let tRes := nextTmp + 4
      let slowLbl := cur + 3
      let joinLbl := cur + 4
      let b0 : IxCC.Lir.Block :=
        { params
          body := (IxCC.Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[
            IxCC.Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
            IxCC.Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16))]
          term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let bStore : IxCC.Lir.Block :=
        { body := #[
            IxCC.Lir.Stmt.store k.width (elemAddrK k arr tSz) (.v tVal),
            IxCC.Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
            IxCC.Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
          term := .jump ⟨joinLbl, [.v arr]⟩
          cold }
      let bSlow : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.call [tRes] (pushUniqWrapIdFast c pw) [.v arr, .v tVal]]
          term := .jump ⟨joinLbl, [.v tRes]⟩
          cold := true }
      let out' := (((out.push b0).push b1).push bStore).push bSlow
      (out', joinLbl, nextTmp + 5, [dst], [])

private def expandCoreStmtsFast (c : InlineCtx) (tbl : Array Nat) (n totalExtra : Nat)
    (term : IxCC.Lir.Term) (cold : Bool) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → IxCC.Lir.Label → IxCC.Lir.VReg → List IxCC.Lir.VReg → List IxCC.Lir.Stmt →
    Array IxCC.Lir.Block → Array IxCC.Lir.Block × IxCC.Lir.Label × IxCC.Lir.VReg
  | 0, _, cur, nextTmp, params, acc, out =>
      let fin : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray, term := relabelTermFast tbl n totalExtra term, cold }
      (out.push fin, cur + 1, nextTmp)
  | rem + 1, i, cur, nextTmp, params, acc, out =>
      if h : i < body.size then
        let (out1, cur1, tmp1, ps1, acc1) :=
          stepCoreFast c cold body[i] cur nextTmp params acc out
        expandCoreStmtsFast c tbl n totalExtra term cold body rem (i + 1) cur1 tmp1 ps1 acc1 out1
      else
        let fin : IxCC.Lir.Block :=
          { params, body := acc.reverse.toArray, term := relabelTermFast tbl n totalExtra term, cold }
        (out.push fin, cur + 1, nextTmp)

private def expandCoreBlocksFast (c : InlineCtx) (blocks : Array IxCC.Lir.Block)
    (tbl : Array Nat) (n totalExtra : Nat) :
    Nat → Nat → IxCC.Lir.Label → IxCC.Lir.VReg → Array IxCC.Lir.Block → Array IxCC.Lir.Block
  | 0, _, _, _, out => out
  | rem + 1, b, cur, nextTmp, out =>
      if h : b < blocks.size then
        let blk := blocks[b]
        let (out1, cur1, tmp1) :=
          expandCoreStmtsFast c tbl n totalExtra blk.term blk.cold blk.body
            blk.body.size 0 cur nextTmp blk.params [] out
        expandCoreBlocksFast c blocks tbl n totalExtra rem (b + 1) cur1 tmp1 out1
      else out

private def inlineCoreFuncFast (c : InlineCtx) (F : IxCC.Lir.Func) : IxCC.Lir.Func :=
  let n := F.blocks.size
  let (tbl, totalExtra, hasSite) :=
    buildCoreLabelTable c F.blocks n 0 0 false ((Array.mkEmpty (n + 1)).push 0)
  if !hasSite then F
  else
    let baseTmp := freshBaseClean F
    let out := expandCoreBlocksFast c F.blocks tbl n totalExtra n 0 0 baseTmp
      (Array.mkEmpty (n + totalExtra))
    { F with blocks := out }

/-! ### Reuse Inlining & Fusion (`inlineReuseFuncFast`) -/

private def deadFieldsGo (mask : UInt64) : Nat → Nat → List Nat → List Nat
  | 0, _, rev => rev.reverse
  | rem + 1, j, rev =>
      let bit : UInt64 := if j + 1 < 64 then (1 : UInt64) <<< UInt64.ofNat (j + 1) else 0
      let rev' := if (mask &&& bit) == 0 then j :: rev else rev
      deadFieldsGo mask rem (j + 1) rev'

private def deadFieldsFast (n : Nat) (mask : UInt64) : List Nat :=
  deadFieldsGo mask n 0 []

/-- `O(1)` classifier matching `IxCC.Cfg.Rc.ArrayInline.classifyReuse` exactly. -/
private def classifyReuseFast (c : InlineCtx) (s : IxCC.Lir.Stmt) : Option ArrReuseSite :=
  match s with
  | .call [dst] f as =>
      if f < c.resetBase || f ≥ c.reuseUEnd then none
      else if f < c.resetUBase then
        let idx := f - c.resetBase
        if h : idx < c.ctorLayouts.size then
          match c.ctorLayouts[idx], as with
          | some (_, lay, cls), [.v x, .imm mask] =>
              if dst != x then some (.reset dst x idx lay cls mask) else none
          | _, _ => none
        else none
      else if f < c.reuseBase then
        let idx := f - c.resetUBase
        if h : idx < c.ctorLayouts.size then
          match c.ctorLayouts[idx], as with
          | some (_, lay, cls), [.v x, .imm mask] =>
              if dst != x then some (.resetU dst x idx lay cls mask) else none
          | _, _ => none
        else none
      else if f < c.reuseUBase then
        let idx := f - c.reuseBase
        if h : idx < c.ctorLayouts.size then
          match c.ctorLayouts[idx], as with
          | some (arity, lay, cls), .v slot :: args =>
              if args.length == arity && dst != slot && !argsContainVReg dst args then
                some (.reuse dst slot idx lay cls args)
              else none
          | _, _ => none
        else none
      else
        let idx := f - c.reuseUBase
        if h : idx < c.ctorLayouts.size then
          match c.ctorLayouts[idx], as with
          | some (arity, lay, cls), .v slot :: args =>
              if args.length == arity && dst != slot && !argsContainVReg dst args then
                some (.reuseU dst slot idx lay cls args)
              else none
          | _, _ => none
        else none
  | _ => none

private def classifyReusePairFromSite (c : InlineCtx) (site1 : ArrReuseSite) (s2 : IxCC.Lir.Stmt) :
    Option ArrReusePair :=
  match site1 with
  | .reset slot x idx1 lay1 cls1 mask =>
      match classifyReuseFast c s2 with
      | some (.reuse dst slot2 idx2 lay2 cls2 args) =>
          if slot == slot2 && cls1 == cls2 && lay1.nobj ≤ lay2.nobj &&
              (deadFieldsFast lay1.nobj mask).isEmpty &&
              dst != x && slot != x && dst != slot &&
              !argsContainVReg dst args && !argsContainVReg slot args then
            some (.fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls2 args)
          else none
      | _ => none
  | .resetU slot x _ lay1 cls1 mask =>
      match classifyReuseFast c s2 with
      | some (.reuseU dst slot2 _ lay2 cls2 args) =>
          if slot == slot2 && cls1 == cls2 && lay1.nobj ≤ lay2.nobj &&
              dst != x && slot != x && dst != slot &&
              !argsContainVReg dst args && !argsContainVReg slot args then
            match deadFieldsFast lay1.nobj mask with
            | [] => some (.fusedResetUReuseU slot x dst lay2 cls2 args)
            | [deadIdx] => some (.fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls2 args)
            | _ => none
          else none
      | _ => none
  | _ => none

private def scanReuseStmts (c : InlineCtx) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → Nat → Bool → Nat × Bool
  | 0, _, extra, hit => (extra, hit)
  | rem + 1, i, extra, hit =>
      let i1 := i + 1
      let i2 := i + 2
      let rem1 := rem - 1
      if h : i < body.size then
        match classifyReuseFast c body[i] with
        | none => scanReuseStmts c body rem i1 extra hit
        | some site1 =>
            if h2 : i1 < body.size then
              match classifyReusePairFromSite c site1 body[i1] with
              | some fp =>
                  scanReuseStmts c body rem1 i2 (extra + reusePairExtra fp) true
              | none =>
                  scanReuseStmts c body rem i1 (extra + reuseSiteExtra site1) true
            else
              (extra + reuseSiteExtra site1, true)
      else (extra, hit)

private def buildReuseLabelTable (c : InlineCtx) (blocks : Array IxCC.Lir.Block) :
    Nat → Nat → Nat → Bool → Array Nat → Array Nat × Nat × Bool
  | 0, _, cur, hit, tbl => (tbl, cur - blocks.size, hit)
  | rem + 1, b, cur, hit, tbl =>
      if h : b < blocks.size then
        let body := blocks[b].body
        let (ex, hit') := scanReuseStmts c body body.size 0 0 hit
        let next := cur + 1 + ex
        buildReuseLabelTable c blocks rem (b + 1) next hit' (tbl.push next)
      else (tbl, cur - blocks.size, hit)

private def stepReuseSingleFast (c : InlineCtx) (cold : Bool) (site : ArrReuseSite)
    (cur : IxCC.Lir.Label) (nextTmp : IxCC.Lir.VReg) (params : List IxCC.Lir.VReg)
    (acc : List IxCC.Lir.Stmt) (out : Array IxCC.Lir.Block) :
    Array IxCC.Lir.Block × IxCC.Lir.Label × IxCC.Lir.VReg × List IxCC.Lir.VReg × List IxCC.Lir.Stmt :=
  match site with
  | .reset dst x idx lay cls mask =>
      let t0 := nextTmp
      let tRes := nextTmp + 1
      let dead := deadFieldsFast lay.nobj mask
      let hdr := IxCC.Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
      let joinLbl := cur + 4
      let hotBody : List IxCC.Lir.Stmt :=
        mkDeadLoads x (nextTmp + 2) dead ++
          mkShellStores x hdr lay.nobj ++
          mkDeadDecs c.decProc (nextTmp + 2) dead
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 3, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
          term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 3, []⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := hotBody.toArray
          term := .jump ⟨joinLbl, [.v x]⟩
          cold }
      let b3 : IxCC.Lir.Block :=
        { body := #[.call [tRes] (c.resetBase + idx) [.v x, .imm mask]]
          term := .jump ⟨joinLbl, [.v tRes]⟩
          cold := true }
      let out' := (((out.push b0).push b1).push b2).push b3
      (out', joinLbl, nextTmp + 2 + dead.length, [dst], [])
  | .resetU dst x _ lay cls mask =>
      let dead := deadFieldsFast lay.nobj mask
      let hdr := IxCC.Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
      let bodyStmts : List IxCC.Lir.Stmt :=
        mkDeadLoads x nextTmp dead ++
          mkShellStores x hdr lay.nobj ++
          mkDeadDecs c.decProc nextTmp dead ++
          [.assign dst (.arg (.v x))]
      (out, cur, nextTmp + dead.length, params, bodyStmts.reverse ++ acc)
  | .reuse dst slot _ lay cls args =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let t2 := nextTmp + 2
      let t3 := nextTmp + 3
      let t4 := nextTmp + 4
      let pubLbl := cur + 7
      let headOff := Int.ofNat (8 * cls)
      let bytes := UInt64.ofNat (IxCC.Rt.Rc.classBytes cls)
      let hdr := IxCC.Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v slot) (.imm 1) ⟨cur + 1, []⟩ ⟨pubLbl, [.v slot]⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t0 (.load .w64 .zero (ctxAddr headOff))]
          term := .br .eq .w64 (.v t0) (.imm 0) ⟨cur + 3, []⟩ ⟨cur + 2, []⟩
          cold := true }
      let b2 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr t0)),
            IxCC.Lir.Stmt.store .w64 (ctxAddr headOff) (.v t1)]
          term := .jump ⟨pubLbl, [.v t0]⟩
          cold := true }
      let b3 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr IxCC.Rt.bumpOff)),
            IxCC.Lir.Stmt.assign t3 (.load .w64 .zero (ctxAddr IxCC.Rt.limitOff))]
          term := .brOvf .addC t4 (.v t2) (.imm bytes) ⟨cur + 4, []⟩ ⟨cur + 6, []⟩
          cold := true }
      let b4 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .ule .w64 (.v t4) (.v t3) ⟨cur + 5, []⟩ ⟨cur + 6, []⟩
          cold := true }
      let b5 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.store .w64 (ctxAddr IxCC.Rt.bumpOff) (.v t4)]
          term := .jump ⟨pubLbl, [.v t2]⟩
          cold := true }
      let b6 : IxCC.Lir.Block :=
        { body := #[]
          term := .fail .heap
          cold := true }
      let pubInit : List IxCC.Lir.Stmt :=
        IxCC.Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
      let out' := ((((((out.push b0).push b1).push b2).push b3).push b4).push b5).push b6
      (out', pubLbl, nextTmp + 5, [dst], pubInit.reverse)
  | .reuseU dst slot _ lay cls args =>
      let hdr := IxCC.Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
      let bodyStmts : List IxCC.Lir.Stmt :=
        .store .w64 (cellAddr slot 0) (.imm hdr) ::
          mkFieldStores slot 0 args ++
          [.assign dst (.arg (.v slot))]
      (out, cur, nextTmp, params, bodyStmts.reverse ++ acc)

private def stepReusePairFast (c : InlineCtx) (cold : Bool) (fp : ArrReusePair)
    (cur : IxCC.Lir.Label) (nextTmp : IxCC.Lir.VReg) (params : List IxCC.Lir.VReg)
    (acc : List IxCC.Lir.Stmt) (out : Array IxCC.Lir.Block) :
    Array IxCC.Lir.Block × IxCC.Lir.Label × IxCC.Lir.VReg × List IxCC.Lir.VReg × List IxCC.Lir.Stmt :=
  match fp with
  | .fusedResetUReuseU slot x dst lay2 cls args =>
      let hdr2 := IxCC.Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
      let fused : List IxCC.Lir.Stmt :=
        .store .w64 (cellAddr x 0) (.imm hdr2) ::
          mkFieldStores x 0 args ++
          [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
      (out, cur, nextTmp, params, fused.reverse ++ acc)
  | .fusedResetUReuseU1 slot x dst lay1 _ deadIdx lay2 cls args =>
      let t0 := nextTmp
      let joinLbl := cur + 2
      let hdr1 := IxCC.Rt.Rc.dynamicHeader lay1.nobj cls lay1.tag 1
      let hdr2 := IxCC.Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
      let b0 : IxCC.Lir.Block :=
        { params
          body := (IxCC.Lir.Stmt.assign t0 (.load .w64 .zero (cellAddr x (Int.ofNat (8 * (deadIdx + 1))))) :: acc).reverse.toArray
          term := .br .tnz .w64 (.v t0) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := (mkShellStores x hdr1 lay1.nobj ++ [IxCC.Lir.Stmt.call [] c.decProc [.v t0]]).toArray
          term := .jump ⟨joinLbl, []⟩
          cold := true }
      let fused : List IxCC.Lir.Stmt :=
        .store .w64 (cellAddr x 0) (.imm hdr2) ::
          mkFieldStores x 0 args ++
          [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
      ((out.push b0).push b1, joinLbl, nextTmp + 1, [], fused.reverse)
  | .fusedResetReuse slot x dst idx1 _ mask _ lay2 cls args =>
      let t0 := nextTmp
      let t1 := nextTmp + 1
      let t2 := nextTmp + 2
      let t3 := nextTmp + 3
      let t4 := nextTmp + 4
      let t5 := nextTmp + 5
      let t6 := nextTmp + 6
      let headOff := Int.ofNat (8 * cls)
      let bytes := UInt64.ofNat (IxCC.Rt.Rc.classBytes cls)
      let hdr2 := IxCC.Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
      let pubInit : List IxCC.Lir.Stmt :=
        IxCC.Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr2) :: mkFieldStores dst 0 args
      let pubLbl := cur + 9
      let b0 : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray
          term := .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
          term := .br .eq .w32 (.v t0) (.imm 0) ⟨pubLbl, [.v x, .v x]⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : IxCC.Lir.Block :=
        { body := #[.call [t1] (c.resetBase + idx1) [.v x, .imm mask]]
          term := .br .tnz .w64 (.v t1) (.imm 1) ⟨cur + 3, []⟩ ⟨pubLbl, [.v t1, .v t1]⟩
          cold := true }
      let b3 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr headOff))]
          term := .br .eq .w64 (.v t2) (.imm 0) ⟨cur + 5, []⟩ ⟨cur + 4, []⟩
          cold := true }
      let b4 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t3 (.load .w64 .zero (cellAddr t2)),
            IxCC.Lir.Stmt.store .w64 (ctxAddr headOff) (.v t3)]
          term := .jump ⟨pubLbl, [.v t1, .v t2]⟩
          cold := true }
      let b5 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.assign t4 (.load .w64 .zero (ctxAddr IxCC.Rt.bumpOff)),
            IxCC.Lir.Stmt.assign t5 (.load .w64 .zero (ctxAddr IxCC.Rt.limitOff))]
          term := .brOvf .addC t6 (.v t4) (.imm bytes) ⟨cur + 6, []⟩ ⟨cur + 8, []⟩
          cold := true }
      let b6 : IxCC.Lir.Block :=
        { body := #[]
          term := .br .ule .w64 (.v t6) (.v t5) ⟨cur + 7, []⟩ ⟨cur + 8, []⟩
          cold := true }
      let b7 : IxCC.Lir.Block :=
        { body := #[IxCC.Lir.Stmt.store .w64 (ctxAddr IxCC.Rt.bumpOff) (.v t6)]
          term := .jump ⟨pubLbl, [.v t1, .v t4]⟩
          cold := true }
      let b8 : IxCC.Lir.Block :=
        { body := #[]
          term := .fail .heap
          cold := true }
      let out' := ((((((((out.push b0).push b1).push b2).push b3).push b4).push b5).push b6).push b7).push b8
      (out', pubLbl, nextTmp + 7, [slot, dst], pubInit.reverse)

private def expandReuseStmtsFast (c : InlineCtx) (tbl : Array Nat) (n totalExtra : Nat)
    (term : IxCC.Lir.Term) (cold : Bool) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → IxCC.Lir.Label → IxCC.Lir.VReg → List IxCC.Lir.VReg → List IxCC.Lir.Stmt →
    Array IxCC.Lir.Block → Array IxCC.Lir.Block × IxCC.Lir.Label × IxCC.Lir.VReg
  | 0, _, cur, nextTmp, params, acc, out =>
      let fin : IxCC.Lir.Block :=
        { params, body := acc.reverse.toArray, term := relabelTermFast tbl n totalExtra term, cold }
      (out.push fin, cur + 1, nextTmp)
  | rem + 1, i, cur, nextTmp, params, acc, out =>
      let i1 := i + 1
      let i2 := i + 2
      let rem1 := rem - 1
      if h : i < body.size then
        let s1 := body[i]
        match classifyReuseFast c s1 with
        | none =>
            expandReuseStmtsFast c tbl n totalExtra term cold body rem i1
              cur nextTmp params (s1 :: acc) out
        | some site1 =>
            if h2 : i1 < body.size then
              match classifyReusePairFromSite c site1 body[i1] with
              | some fp =>
                  let (out1, cur1, tmp1, ps1, acc1) :=
                    stepReusePairFast c cold fp cur nextTmp params acc out
                  expandReuseStmtsFast c tbl n totalExtra term cold body rem1 i2
                    cur1 tmp1 ps1 acc1 out1
              | none =>
                  let (out1, cur1, tmp1, ps1, acc1) :=
                    stepReuseSingleFast c cold site1 cur nextTmp params acc out
                  expandReuseStmtsFast c tbl n totalExtra term cold body rem i1
                    cur1 tmp1 ps1 acc1 out1
            else
              let (out1, cur1, tmp1, ps1, acc1) :=
                stepReuseSingleFast c cold site1 cur nextTmp params acc out
              let fin : IxCC.Lir.Block :=
                { params := ps1, body := acc1.reverse.toArray
                  term := relabelTermFast tbl n totalExtra term, cold }
              (out1.push fin, cur1 + 1, tmp1)
      else
        let fin : IxCC.Lir.Block :=
          { params, body := acc.reverse.toArray, term := relabelTermFast tbl n totalExtra term, cold }
        (out.push fin, cur + 1, nextTmp)

private def expandReuseBlocksFast (c : InlineCtx) (blocks : Array IxCC.Lir.Block)
    (tbl : Array Nat) (n totalExtra : Nat) :
    Nat → Nat → IxCC.Lir.Label → IxCC.Lir.VReg → Array IxCC.Lir.Block → Array IxCC.Lir.Block
  | 0, _, _, _, out => out
  | rem + 1, b, cur, nextTmp, out =>
      if h : b < blocks.size then
        let blk := blocks[b]
        let (out1, cur1, tmp1) :=
          expandReuseStmtsFast c tbl n totalExtra blk.term blk.cold blk.body
            blk.body.size 0 cur nextTmp blk.params [] out
        expandReuseBlocksFast c blocks tbl n totalExtra rem (b + 1) cur1 tmp1 out1
      else out

private def inlineReuseFuncFast (c : InlineCtx) (F : IxCC.Lir.Func) : IxCC.Lir.Func :=
  let n := F.blocks.size
  let (tbl, totalExtra, hasSite) :=
    buildReuseLabelTable c F.blocks n 0 0 false ((Array.mkEmpty (n + 1)).push 0)
  if !hasSite then F
  else
    let baseTmp := freshBaseClean F
    let out := expandReuseBlocksFast c F.blocks tbl n totalExtra n 0 0 baseTmp
      (Array.mkEmpty (n + totalExtra))
    { F with blocks := out }

private def finishFuncsLoop (c : InlineCtx) (funcs : Array IxCC.Lir.Func) :
    Nat → Nat → Array IxCC.Lir.Func → Array IxCC.Lir.Func
  | 0, _, out => out
  | rem + 1, i, out =>
      if h : i < funcs.size then
        let F := funcs[i]
        let F' :=
          if i < c.sourceCount then inlineReuseFuncFast c (inlineCoreFuncFast c F)
          else if i == c.decProc && F == IxCC.Rt.Rc.Gen.decArr then
            IxCC.Cfg.Rc.FastDecArr.fastDecArr
          else F
        finishFuncsLoop c funcs rem (i + 1) (out.push F')
      else out

/-- Linear-time `O(V + I)` mirror of `IxCC.Cfg.Rc.ArrayInline.finishProgram`, bit-for-bit identical. -/
private def finishProgramClean (c : InlineCtx) (p : IxCC.Lir.Program) : IxCC.Lir.Program :=
  let n := p.funcs.size
  { p with funcs := finishFuncsLoop c p.funcs n 0 (Array.mkEmpty n) }

/-! ## Section 4: Linear-Time `O(V + E)` Fail-Closed `Lir.Program` Well-Formedness Checker -/

private def wfSite (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (b : IxCC.Lir.Label) : String :=
  s!"function {fi}{if f.name.isEmpty then "" else s!" ({f.name})"} block {b}"

private def wfPredSuccs (preds : Array Nat) : List IxCC.Lir.Label → Array Nat
  | [] => preds
  | s :: rest =>
      let preds' :=
        if h : s < preds.size then preds.set s (preds[s] + 1) else preds
      wfPredSuccs preds' rest

private def wfPredCounts (blocks : Array IxCC.Lir.Block) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, preds => preds
  | rem + 1, b, preds =>
      if h : b < blocks.size then
        wfPredCounts blocks rem (b + 1) (wfPredSuccs preds blocks[b].term.succs)
      else preds

private def wfCheckAddrs (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (b i : Nat) :
    List IxCC.Lir.Addr → Except String Unit
  | [] => .ok ()
  | m :: rest =>
      if IxCC.Lir.fitsI32 m.disp then wfCheckAddrs fi f b i rest
      else .error s!"{wfSite fi f b} statement {i}: displacement {m.disp} does not fit i32"

private def wfCheckEdges (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (preds : Array Nat)
    (b : Nat) (multi : Bool) : List IxCC.Lir.Edge → Except String Unit
  | [] => .ok ()
  | e :: rest =>
      match f.blocks[e.target]? with
      | none => .error s!"{wfSite fi f b}: edge to missing block {e.target}"
      | some target =>
          if e.target == 0 then
            .error s!"{wfSite fi f b}: edge to the entry block"
          else if e.args.length != target.params.length then
            .error s!"{wfSite fi f b}: edge to block {e.target} passes {e.args.length} arguments for {target.params.length} parameters"
          else if multi && (match preds[e.target]? with | some cnt => cnt ≥ 2 | none => false) then
            .error s!"{wfSite fi f b}: critical edge to block {e.target}"
          else wfCheckEdges fi f preds b multi rest

private def wfCheckStmts (funcs : Array IxCC.Lir.Func) (calleeLimit : Nat)
    (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (b : Nat) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, i =>
      let nextI := i + 1
      match body[i]? with
      | some stmt =>
          match wfCheckAddrs fi f b i stmt.addrs with
          | .error e => .error e
          | .ok () =>
              let storeRes : Except String Unit :=
                match stmt with
                | .store w m _ =>
                    if m.hitsProtectedCtx w.bytes then
                      .error s!"{wfSite fi f b} statement {i}: store may reach the context's entrySp or stackLimit cell"
                    else .ok ()
                | _ => .ok ()
              match storeRes with
              | .error e => .error e
              | .ok () =>
                  let callRes : Except String Unit :=
                    match stmt with
                    | .call rs g as =>
                        if g < calleeLimit then
                          match funcs[g]? with
                          | some callee =>
                              if as.length != callee.params.length then
                                .error s!"{wfSite fi f b} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
                              else if rs.length != callee.results then
                                .error s!"{wfSite fi f b} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
                              else .ok ()
                          | none => .error s!"{wfSite fi f b} statement {i}: call to missing function {g}"
                        else .error s!"{wfSite fi f b} statement {i}: call to missing function {g}"
                    | _ => .ok ()
                  match callRes with
                  | .error e => .error e
                  | .ok () => wfCheckStmts funcs calleeLimit fi f b body rem nextI
      | none => .ok ()

private def wfCheckTerm (funcs : Array IxCC.Lir.Func) (calleeLimit : Nat)
    (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (b : Nat) : IxCC.Lir.Term → Except String Unit
  | .ret as =>
      if as.length == f.results then .ok ()
      else .error s!"{wfSite fi f b}: returns {as.length} values of {f.results}"
  | .tail g as =>
      if g < calleeLimit then
        match funcs[g]? with
        | some callee =>
            if as.length != callee.params.length then
              .error s!"{wfSite fi f b}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
            else if callee.results != f.results then
              .error s!"{wfSite fi f b}: tail call to {g} returns {callee.results} values of {f.results}"
            else .ok ()
        | none => .error s!"{wfSite fi f b}: tail call to missing function {g}"
      else .error s!"{wfSite fi f b}: tail call to missing function {g}"
  | _ => .ok ()

private def wfCheckShapeBlocks (funcs : Array IxCC.Lir.Func) (calleeLimit : Nat)
    (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (preds : Array Nat) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, b =>
      let nextB := b + 1
      match f.blocks[b]? with
      | some blk =>
          let edges := blk.term.edges
          match wfCheckEdges fi f preds b (edges.length ≥ 2) edges with
          | .error e => .error e
          | .ok () =>
              match wfCheckStmts funcs calleeLimit fi f b blk.body blk.body.size 0 with
              | .error e => .error e
              | .ok () =>
                  match wfCheckTerm funcs calleeLimit fi f b blk.term with
                  | .error e => .error e
                  | .ok () => wfCheckShapeBlocks funcs calleeLimit fi f preds rem nextB
      | none => .ok ()

private def checkShapeClean (funcs : Array IxCC.Lir.Func) (calleeLimit : Nat)
    (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) : Except String Unit :=
  match f.blocks[0]? with
  | none => .error s!"function {fi} has no blocks"
  | some blk0 =>
      if !blk0.params.isEmpty then
        .error s!"{wfSite fi f 0}: the entry block has parameters"
      else
        let n := f.blocks.size
        let preds := wfPredCounts f.blocks n 0 (Array.replicate n 0)
        wfCheckShapeBlocks funcs calleeLimit fi f preds n 0

/-! ### Fast `O(V + E)` RPO, Cooper–Harvey–Kennedy Dominators, & Euler Tour `(tin, tout)` -/

private def countEdgesBlocks (blocks : Array IxCC.Lir.Block) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, b, acc =>
      let nextB := b + 1
      match blocks[b]? with
      | some blk => countEdgesBlocks blocks rem nextB (acc + blk.term.edges.length)
      | none => acc

private def postorderDfs (blocks : Array IxCC.Lir.Block) (n : Nat) :
    Nat → List (IxCC.Lir.Label × List IxCC.Lir.Label) → Array Bool → Array IxCC.Lir.Label →
    Array IxCC.Lir.Label
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, []) :: rest, visited, post =>
      postorderDfs blocks n fuel rest visited (post.push b)
  | fuel + 1, (b, s :: ss) :: rest, visited, post =>
      if s < n then
        if hv : s < visited.size then
          if !visited[s] then
            let succs := match blocks[s]? with | some blk => blk.term.succs | none => []
            postorderDfs blocks n fuel ((s, succs) :: (b, ss) :: rest) (visited.set s true hv) post
          else
            postorderDfs blocks n fuel ((b, ss) :: rest) visited post
        else postorderDfs blocks n fuel ((b, ss) :: rest) visited post
      else postorderDfs blocks n fuel ((b, ss) :: rest) visited post

private def setNatAt (arr : Array Nat) (idx val : Nat) : Array Nat :=
  if h : idx < arr.size then arr.set idx val h else arr

private def getNatAt (arr : Array Nat) (idx defaultVal : Nat) : Nat :=
  if h : idx < arr.size then arr[idx] else defaultVal

private def buildRpoAndIdx (post : Array IxCC.Lir.Label) (n : Nat) :
    Nat → Nat → Array IxCC.Lir.Label → Array Nat → Array IxCC.Lir.Label × Array Nat
  | 0, _, order, rpoIdx => (order, rpoIdx)
  | rem + 1, i, order, rpoIdx =>
      let nextI := i + 1
      let pIdx := n - 1 - i
      match post[pIdx]? with
      | some b =>
          let order' := order.push b
          let rpoIdx' := setNatAt rpoIdx b i
          buildRpoAndIdx post n rem nextI order' rpoIdx'
      | none => (order, rpoIdx)

private def pushRpoPredsSuccs (rpoIdx : Array Nat) (uRpo n : Nat)
    (rpoPreds : Array (List Nat)) : List IxCC.Lir.Label → Array (List Nat)
  | [] => rpoPreds
  | v :: rest =>
      let rpoPreds' :=
        if hv : v < rpoIdx.size then
          let vRpo := rpoIdx[v]
          if hr : vRpo < rpoPreds.size then
            rpoPreds.set vRpo (uRpo :: rpoPreds[vRpo]) hr
          else rpoPreds
        else rpoPreds
      pushRpoPredsSuccs rpoIdx uRpo n rpoPreds' rest

private def buildRpoPreds (blocks : Array IxCC.Lir.Block) (rpoIdx : Array Nat) (n : Nat) :
    Nat → Nat → Array (List Nat) → Array (List Nat)
  | 0, _, rpoPreds => rpoPreds
  | rem + 1, u, rpoPreds =>
      let nextU := u + 1
      match blocks[u]? with
      | some blk =>
          let uRpo := getNatAt rpoIdx u 0
          let rpoPreds' := pushRpoPredsSuccs rpoIdx uRpo n rpoPreds blk.term.succs
          buildRpoPreds blocks rpoIdx n rem nextU rpoPreds'
      | none => rpoPreds

private def chkIntersect (idomRpo : Array Nat) : Nat → Nat → Nat → Nat
  | 0, f1, _ => f1
  | fuel + 1, f1, f2 =>
      if f1 == f2 then f1
      else if f1 > f2 then
        chkIntersect idomRpo fuel (getNatAt idomRpo f1 0) f2
      else
        chkIntersect idomRpo fuel f1 (getNatAt idomRpo f2 0)

private def chkMeetPreds (idomRpo : Array Nat) (n : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | p :: rest =>
      let pIdom := getNatAt idomRpo p n
      if pIdom == n then
        chkMeetPreds idomRpo n acc rest
      else if acc == n then
        chkMeetPreds idomRpo n p rest
      else
        let acc' := chkIntersect idomRpo (2 * n) acc p
        chkMeetPreds idomRpo n acc' rest

private def chkPass (rpoPreds : Array (List Nat)) (n : Nat) :
    Nat → Nat → Array Nat → Bool → Array Nat × Bool
  | 0, _, idomRpo, changed => (idomRpo, changed)
  | rem + 1, v, idomRpo, changed =>
      let nextV := v + 1
      match rpoPreds[v]? with
      | some ps =>
          let newIdom := chkMeetPreds idomRpo n n ps
          let curIdom := getNatAt idomRpo v n
          if newIdom != curIdom then
            chkPass rpoPreds n rem nextV (setNatAt idomRpo v newIdom) true
          else
            chkPass rpoPreds n rem nextV idomRpo changed
      | none => (idomRpo, changed)

private def chkFix (rpoPreds : Array (List Nat)) (n : Nat) :
    Nat → Array Nat → Option (Array Nat)
  | 0, _ => none
  | fuel + 1, idomRpo =>
      let (idom', changed) := chkPass rpoPreds n (n - 1) 1 idomRpo false
      if !changed then some idom'
      else chkFix rpoPreds n fuel idom'

private def pushChildAt (children : Array (List Nat)) (p v : Nat) : Array (List Nat) :=
  if hp : p < children.size then children.set p (v :: children[p]) hp else children

private def buildDomChildren (idomRpo : Array Nat) :
    Nat → Nat → Array (List Nat) → Array (List Nat)
  | 0, _, children => children
  | rem + 1, v, children =>
      let nextV := v + 1
      match idomRpo[v]? with
      | some p =>
          buildDomChildren idomRpo rem nextV (pushChildAt children p v)
      | none => children

private def eulerTourDfs (children : Array (List Nat)) :
    Nat → List (Nat × List Nat) → Nat → Array Nat → Array Nat → Nat × Array Nat × Array Nat
  | 0, _, timer, tin, tout => (timer, tin, tout)
  | _, [], timer, tin, tout => (timer, tin, tout)
  | fuel + 1, (u, []) :: rest, timer, tin, tout =>
      eulerTourDfs children fuel rest timer tin (setNatAt tout u (timer - 1))
  | fuel + 1, (u, c :: cs) :: rest, timer, tin, tout =>
      let nextTimer := timer + 1
      let tin' := setNatAt tin c timer
      let cKids := match children[c]? with | some ks => ks | none => []
      eulerTourDfs children fuel ((c, cKids) :: (u, cs) :: rest) nextTimer tin' tout

private def verifyPredAncestors (tinRpo toutRpo : Array Nat) (pIn pOut : Nat) : List Nat → Bool
  | [] => true
  | uRpo :: rest =>
      match tinRpo[uRpo]?, toutRpo[uRpo]? with
      | some uIn, some uOut =>
          if pIn ≤ uIn && uOut ≤ pOut then
            verifyPredAncestors tinRpo toutRpo pIn pOut rest
          else false
      | _, _ => false

private def verifyDomOne (idomRpo : Array Nat) (rpoPreds : Array (List Nat))
    (tinRpo toutRpo : Array Nat) (v : Nat) : Bool :=
  match idomRpo[v]? with
  | some p =>
      if p < v then
        match tinRpo[p]?, toutRpo[p]?, rpoPreds[v]? with
        | some pIn, some pOut, some ps => verifyPredAncestors tinRpo toutRpo pIn pOut ps
        | _, _, _ => false
      else false
  | none => false

private def verifyDomSound (idomRpo : Array Nat) (rpoPreds : Array (List Nat))
    (tinRpo toutRpo : Array Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, v =>
      if verifyDomOne idomRpo rpoPreds tinRpo toutRpo v then
        verifyDomSound idomRpo rpoPreds tinRpo toutRpo rem (v + 1)
      else false

private def mapTourToBlocks (order tinRpo toutRpo : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, tin, tout => (tin, tout)
  | rem + 1, i, tin, tout =>
      let nextI := i + 1
      match order[i]? with
      | some b =>
          let tIn := getNatAt tinRpo i 0
          let tOut := getNatAt toutRpo i 0
          mapTourToBlocks order tinRpo toutRpo rem nextI (setNatAt tin b tIn) (setNatAt tout b tOut)
      | none => (tin, tout)

/-! ### Fast Unique Definitions & `O(1)` Dominance Use Checks -/

private def wfTopList (m : Nat) : List IxCC.Lir.VReg → Nat
  | [] => m
  | x :: xs => wfTopList (max m (x + 1)) xs

private def wfDefBoundStmts (body : Array IxCC.Lir.Stmt) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | rem + 1, i, m =>
      if h : i < body.size then
        wfDefBoundStmts body rem (i + 1) (wfTopList m body[i].defs)
      else m

private def wfDefBoundBlocks (blocks : Array IxCC.Lir.Block) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | rem + 1, b, m =>
      if h : b < blocks.size then
        let blk := blocks[b]
        let m1 := wfTopList m blk.params
        let m2 := wfDefBoundStmts blk.body blk.body.size 0 m1
        wfDefBoundBlocks blocks rem (b + 1) (wfTopList m2 blk.term.defs)
      else m

private def defBoundFast (f : IxCC.Lir.Func) : Nat :=
  wfDefBoundBlocks f.blocks f.blocks.size 0 (wfTopList 0 f.params)

private def wfDefineList (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n b pos : Nat)
    (defBlk defPos : Array Nat) :
    List IxCC.Lir.VReg → Except String (Array Nat × Array Nat)
  | [] => .ok (defBlk, defPos)
  | x :: xs =>
      if h1 : x < defBlk.size then
        if defBlk[x] != n then
          .error s!"{wfSite fi f b}: v{x} is defined twice"
        else
          let defBlk' := defBlk.set x b h1
          let defPos' := setNatAt defPos x pos
          wfDefineList fi f n b pos defBlk' defPos' xs
      else
        .error s!"{wfSite fi f b}: internal defBound overflow for v{x}"

private def wfDefineStmts (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n b : Nat)
    (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → Array Nat → Array Nat → Except String (Array Nat × Array Nat)
  | 0, _, defBlk, defPos => .ok (defBlk, defPos)
  | rem + 1, i, defBlk, defPos =>
      let nextI := i + 1
      let pos := 2 * i + 2
      match body[i]? with
      | some stmt =>
          match wfDefineList fi f n b pos defBlk defPos stmt.defs with
          | .error e => .error e
          | .ok (db', dp') => wfDefineStmts fi f n b body rem nextI db' dp'
      | none => .ok (defBlk, defPos)

private def wfDefineBlocks (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n : Nat) :
    Nat → Nat → Array Nat → Array Nat → Except String (Array Nat × Array Nat)
  | 0, _, defBlk, defPos => .ok (defBlk, defPos)
  | rem + 1, b, defBlk, defPos =>
      let nextB := b + 1
      match f.blocks[b]? with
      | some blk =>
          match wfDefineList fi f n b 0 defBlk defPos blk.params with
          | .error e => .error e
          | .ok (db1, dp1) =>
              match wfDefineStmts fi f n b blk.body blk.body.size 0 db1 dp1 with
              | .error e => .error e
              | .ok (db2, dp2) =>
                  match wfDefineList fi f n b (2 * blk.body.size + 2) db2 dp2 blk.term.defs with
                  | .error e => .error e
                  | .ok (db3, dp3) => wfDefineBlocks fi f n rem nextB db3 dp3
      | none => .ok (defBlk, defPos)

private def wfCheckUseList (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n : Nat)
    (defBlk defPos tin tout : Array Nat) (b tbIn tbOut pos : Nat) :
    List IxCC.Lir.VReg → Except String Unit
  | [] => .ok ()
  | x :: xs =>
      let db := getNatAt defBlk x n
      if db ≥ n then
        .error s!"{wfSite fi f b}: v{x} is used but never defined"
      else if db == b then
        let dpos := getNatAt defPos x pos
        if dpos < pos then
          wfCheckUseList fi f n defBlk defPos tin tout b tbIn tbOut pos xs
        else
          .error s!"{wfSite fi f b}: the definition of v{x} (block {db}) does not dominate its use"
      else
        let domOk :=
          match tin[db]?, tout[db]? with
          | some dIn, some dOut => dIn ≤ tbIn && tbOut ≤ dOut
          | _, _ => false
        if domOk then
          wfCheckUseList fi f n defBlk defPos tin tout b tbIn tbOut pos xs
        else
          .error s!"{wfSite fi f b}: the definition of v{x} (block {db}) does not dominate its use"

private def wfCheckUseStmts (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n : Nat)
    (defBlk defPos tin tout : Array Nat) (b tbIn tbOut : Nat) (body : Array IxCC.Lir.Stmt) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, i =>
      let nextI := i + 1
      let pos := 2 * i + 1
      match body[i]? with
      | some stmt =>
          match wfCheckUseList fi f n defBlk defPos tin tout b tbIn tbOut pos stmt.uses with
          | .error e => .error e
          | .ok () => wfCheckUseStmts fi f n defBlk defPos tin tout b tbIn tbOut body rem nextI
      | none => .ok ()

private def wfCheckUseBlocks (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) (n : Nat)
    (defBlk defPos tin tout : Array Nat) : Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, b =>
      let nextB := b + 1
      match f.blocks[b]? with
      | some blk =>
          let tbIn := getNatAt tin b 0
          let tbOut := getNatAt tout b 0
          match wfCheckUseStmts fi f n defBlk defPos tin tout b tbIn tbOut blk.body blk.body.size 0 with
          | .error e => .error e
          | .ok () =>
              match wfCheckUseList fi f n defBlk defPos tin tout b tbIn tbOut
                  (2 * blk.body.size + 1) blk.term.uses with
              | .error e => .error e
              | .ok () =>
                  match wfCheckUseList fi f n defBlk defPos tin tout b tbIn tbOut
                      (2 * blk.body.size + 3) blk.term.edgeUses with
                  | .error e => .error e
                  | .ok () => wfCheckUseBlocks fi f n defBlk defPos tin tout rem nextB
      | none => .ok ()

private def checkSsaClean (fi : IxCC.Lir.FunId) (f : IxCC.Lir.Func) : Except String Unit :=
  match f.blocks[0]? with
  | none => .error s!"function {fi} has no blocks"
  | some blk0 =>
      let n := f.blocks.size
      let eCnt := countEdgesBlocks f.blocks n 0 0
      let visited0 := (Array.replicate n false).set! 0 true
      let post := postorderDfs f.blocks n (2 * n + eCnt + 1) [(0, blk0.term.succs)] visited0
        (Array.mkEmpty n)
      if post.size != n then
        .error s!"function {fi}: unreachable blocks"
      else
        let (order, rpoIdx) :=
          buildRpoAndIdx post n n 0 (Array.mkEmpty n) (Array.replicate n 0)
        if order[0]? != some 0 then
          .error s!"function {fi}: entry block not first in RPO"
        else
          let bound := defBoundFast f
          let defBlk0 := Array.replicate bound n
          let defPos0 := Array.replicate bound 0
          match wfDefineList fi f n 0 0 defBlk0 defPos0 f.params with
          | .error e => .error e
          | .ok (db1, dp1) =>
              match wfDefineBlocks fi f n n 0 db1 dp1 with
              | .error e => .error e
              | .ok (defBlk, defPos) =>
                  if n == 1 then
                    wfCheckUseBlocks fi f n defBlk defPos #[0] #[0] n 0
                  else
                    let rpoPreds := buildRpoPreds f.blocks rpoIdx n n 0 (Array.replicate n [])
                    let idom0 := (Array.replicate n n).set! 0 0
                    match chkFix rpoPreds n (n * n + 2) idom0 with
                    | none => .error s!"function {fi}: dominator fixpoint did not converge"
                    | some idomRpo =>
                        let children := buildDomChildren idomRpo (n - 1) 1 (Array.replicate n [])
                        let tin0 := (Array.replicate n 0).set! 0 0
                        let tout0 := Array.replicate n 0
                        let rootKids := match children[0]? with | some ks => ks | none => []
                        let (timer, tinRpo, toutRpo) :=
                          eulerTourDfs children (2 * n + 1) [(0, rootKids)] 1 tin0 tout0
                        if timer != n then
                          .error s!"function {fi}: dominator tree is incomplete"
                        else if !verifyDomSound idomRpo rpoPreds tinRpo toutRpo (n - 1) 1 then
                          .error s!"function {fi}: dominator tree soundness check failed"
                        else
                          let (tin, tout) :=
                            mapTourToBlocks order tinRpo toutRpo n 0
                              (Array.replicate n 0) (Array.replicate n 0)
                          wfCheckUseBlocks fi f n defBlk defPos tin tout n 0

private def checkFuncsLoop (funcs : Array IxCC.Lir.Func) (drop : Nat) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, fi =>
      let nextFi := fi + 1
      match funcs[fi]? with
      | some f =>
          let calleeLimit :=
            if fi < drop then drop
            else if fi == drop then drop + 1
            else funcs.size
          match checkShapeClean funcs calleeLimit fi f with
          | .error e => .error e
          | .ok () =>
              match checkSsaClean fi f with
              | .error e => .error e
              | .ok () => checkFuncsLoop funcs drop rem nextFi
      | none => .ok ()

/-- Single-pass fail-closed LIR well-formedness check equivalent to checking `program0.check`,
`(program0.push dropWrapper).check`, and (when `mainLimit > drop`, i.e. `--stdin` `entryFn`
is appended at `drop + 1`) `prog'.check`: verifies `program.main < mainLimit` and
`program.main < program.funcs.size`, checks every `fi < drop` against callee bound `drop`,
`fi == drop` against `drop + 1`, and `fi > drop` (`entryFn`) against `program.funcs.size`. -/
private def checkProgramWithDropClean (program : IxCC.Lir.Program) (drop mainLimit : Nat) :
    Except String Unit :=
  if !(program.main < mainLimit) || !(program.main < program.funcs.size) then
    .error s!"main function {program.main} is missing"
  else
    checkFuncsLoop program.funcs drop program.funcs.size 0

/-! ## Section 5: Standard-Input (`--stdin`) Entry Wrappers, `ArgRep` & Clobber Remapping -/

/-- Exact LIR mirror of `IxCC.Recheck.RcReplay.bytesArrEntry`: converts the `List UInt8` laid out
by `X86.Exe.Bytes.layList` into a fresh dynamic `.boxed` `ArrCell` (`refs = 1`) via
`Rt.Rc.Array.wrapOfList` (`wrapOfListFn = arrOpWrapperId l 10 = ctx.arrBase + 25`), then
tail-calls `rootFn`. -/
private def bytesArrEntryClean (sym : String) (wrapOfListFn rootFn : IxCC.Lir.FunId) :
    IxCC.Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[{
    body := #[.call [1] wrapOfListFn [.v 0]]
    term := .tail rootFn [.v 1]
  }]

/-- Exact LIR mirror of `IxCC.Recheck.RcReplay.bytesListEntry`: walks the `List.cons` chain laid
out by `X86.Exe.Bytes.layList`, re-stamping each cell's 64-bit header in-place from
`Rt.immortalHeader 2 1` to `Rt.Rc.dynamicHeader 2 3 1 1` (`scan = 2, cls = 3, tag = 1, refs = 1`),
then tail-calls `rootFn`. Zero allocation, zero critical edges. -/
private def bytesListEntryClean (sym : String) (rootFn : IxCC.Lir.FunId) : IxCC.Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[
    { term := .jump { target := 1, args := [.v 0] } },
    { params := [1]
      term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } },
    { body := #[
        .store .w64 { base := some (.v 1), disp := 0 } (.imm (IxCC.Rt.Rc.dynamicHeader 2 3 1 1)),
        .assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })
      ]
      term := .jump { target := 1, args := [.v 2] } },
    { term := .tail rootFn [.v 0] }]

private def stdinUseNativeBytes (packTail : ByteArray) : Except String Bool :=
  if packTail.size < 27 then
    .error s!"stdin: truncated exeTail ({packTail.size} bytes)"
  else
    let exeKind := packTail.get! 16
    if exeKind == 3 then .ok true
    else if exeKind == 1 then .ok false
    else .error s!"stdin: unexpected exeKind {exeKind}"

private def isNatPrimSlowEntry (slowEntries : List (IxCC.Lam.Prim × IxCC.Fir.FunId))
    (rootFn : IxCC.Fir.FunId) : List IxCC.Lam.Prim → Bool
  | [] => false
  | op :: rest =>
      if slowEntries.lookup op == some rootFn then true
      else isNatPrimSlowEntry slowEntries rootFn rest

/-- Mirror of `wrapCellsBytesProgram` (`useCells == true`) and `wrapBytesProgram`
(`useCells == false`): appends `bytesArrEntryClean` (when `exeKind == 3`) or
`bytesListEntryClean` (when `exeKind == 1`) at `entryFn = program.funcs.size` (after `drop`).
In counted-cells mode `rootFn = main` is already `.internal`, so `program.funcs` is extended by a
pure `.push` exporting `sym ++ ".bytes"`; in plain-RC mode `rootFn` is demoted to `.internal` and
the wrapper exports `sym` (or `sym ++ ".bytes"` if `StageShapeBox` fell back to plain-RC from
`(flags &&& 0x08) == 0`). -/
private def wrapStdinProgramClean (ctx : InlineCtx) (inp : CfgOut)
    (main drop : IxCC.Lir.FunId) (rootsFinal : List (IxCC.Lir.FunId × String))
    (program : IxCC.Lir.Program) :
    Except (UInt8 × String) (IxCC.Lir.Program × IxCC.Lir.FunId) :=
  match stdinUseNativeBytes inp.packTail with
  | .error e => .error (2, e)
  | .ok useNativeBytes =>
    -- `Cfg.Rc.ArrayNative.arrOpWrapperId l 10 = arrBase l + 15 + 10 = wrapOfList`
    let wrapOfListFn := ctx.arrBase + 25
    if inp.useCells then
      match rootsFinal[0]? with
      | none =>
        .error (1, "cells.stdin: counted-cells stdin entry wrapper declined (missing root 0)")
      | some (_, sym) =>
        let rootFn := main
        if rootFn == ctx.init || rootFn == drop ||
            isNatPrimSlowEntry inp.slowEntries rootFn IxCC.Rt.NatCells.natPrims then
          .error (1, "cells.stdin: counted-cells stdin entry wrapper declined (invalid root 0)")
        else
          match program.funcs[rootFn]? with
          | none =>
            .error (1, "cells.stdin: counted-cells stdin entry wrapper declined (missing root 0 func)")
          | some rf =>
            if rf.params.length == 1 && rf.results == 1 then
              let entrySym := sym ++ ".bytes"
              let entryFn := program.funcs.size
              let entryFunc :=
                if useNativeBytes then
                  bytesArrEntryClean entrySym wrapOfListFn rootFn
                else
                  bytesListEntryClean entrySym rootFn
              let program' : IxCC.Lir.Program :=
                { program with main := entryFn, funcs := program.funcs.push entryFunc }
              .ok (program', entryFn)
            else
              .error (1, "cells.stdin: counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)")
    else
      match rootsFinal[0]? with
      | none =>
        .error (1, "rc.stdin: plain-RC stdin entry wrapper declined (missing root 0)")
      | some (rootFn, sym) =>
        if rootFn == ctx.init || rootFn == drop then
          .error (1, "rc.stdin: plain-RC stdin entry wrapper declined (invalid root 0)")
        else if hRoot : rootFn < program.funcs.size then
          let rf := program.funcs[rootFn]
          if rf.params.length == 1 && rf.results == 1 then
            let entrySym := if (inp.flags &&& 0x08) == 0 then sym ++ ".bytes" else sym
            let entryFn := program.funcs.size
            let entryFunc :=
              if useNativeBytes then
                bytesArrEntryClean entrySym wrapOfListFn rootFn
              else
                bytesListEntryClean entrySym rootFn
            let funcs' := (program.funcs.set rootFn { rf with conv := .internal } hRoot).push entryFunc
            let program' : IxCC.Lir.Program := { program with main := entryFn, funcs := funcs' }
            .ok (program', entryFn)
          else
            .error (1, "rc.stdin: plain-RC stdin entry wrapper declined (root 0 must have 1 param and 1 result)")
        else
          .error (1, "rc.stdin: plain-RC stdin entry wrapper declined (missing root 0 func)")

private def cellsUserRootsClean (slow : IxCC.Rt.NatCells.NatSlow)
    (roots : List (IxCC.Fir.FunId × String)) : List (IxCC.Fir.FunId × String) :=
  roots.filter fun (f, _) => !IxCC.Rt.NatCells.natPrims.any fun op => slow.entry op == some f

private def cellsRepsClean (lowered : IxCC.Cfg.Rc.Public.Lowered) (natCells : Bool)
    (entryFn? : Option IxCC.Lir.FunId) (f : IxCC.Lir.FunId) :
    Option (List IxCC.Xv.Stacking.ArgRep) :=
  if entryFn? == some f then
    some [.word]
  else if natCells && lowered.runtime.roots.any (·.1 ≤ f) then
    lowered.runtime.program.funcs[f]?.map fun fn => fn.params.map fun _ => .word
  else
    lowered.reps f

private def buildRemappedMeta (c : InlineCtx) (inv : Array IxCC.Lir.FunId)
    (defaultClobbers : List IxCC.X86.GPR) (lowered : IxCC.Cfg.Rc.Public.Lowered)
    (useCells : Bool) (entryFn? : Option IxCC.Lir.FunId) :
    Nat → Nat → Array (List IxCC.X86.GPR) → Array (Option (List IxCC.Xv.Stacking.ArgRep)) →
    Array (List IxCC.X86.GPR) × Array (Option (List IxCC.Xv.Stacking.ArgRep))
  | 0, _, clobs, reps => (clobs, reps)
  | rem + 1, newId, clobs, reps =>
      if h : newId < inv.size then
        let oldId := inv[newId]
        let cl := arrClobbersFast c defaultClobbers oldId
        let rp := cellsRepsClean lowered useCells entryFn? oldId
        buildRemappedMeta c inv defaultClobbers lowered useCells entryFn? rem (newId + 1)
          (clobs.push cl) (reps.push rp)
      else
        buildRemappedMeta c inv defaultClobbers lowered useCells entryFn? rem (newId + 1)
          (clobs.push defaultClobbers) (reps.push none)

/-! ## Section 6: Stage Entry Point (`CfgOut` → `LowerOut`) -/

/-- If `StageSrcRel` optimistically encoded `exeKind = 0` (`cells-argv`, `<sym>.placed`) for
`cmd == 2`, but `StageShapeBox` fell back to plain-RC (`useCells == false`) because the `.ixe`
carried no `NatLib`, downgrade `exeTail` to `exeKind = 2` (`plain-argv`) and strip the 7-byte
`".placed"` suffix so `StageExe` links against the emitted plain-RC `cx_<root>` export. -/
private def downgradeCellsArgvTail (tail : ByteArray) : ByteArray :=
  if tail.size ≥ 34 && tail.get! 16 == 0 then
    match readU32LE tail 23 with
    | some symLen =>
      if symLen ≥ 7 && 27 + symLen == tail.size &&
         tail.get! (tail.size - 7) == 46 &&
         tail.get! (tail.size - 6) == 112 &&
         tail.get! (tail.size - 5) == 108 &&
         tail.get! (tail.size - 4) == 97 &&
         tail.get! (tail.size - 3) == 99 &&
         tail.get! (tail.size - 2) == 101 &&
         tail.get! (tail.size - 1) == 100 then
        let newLen := symLen - 7
        let u := UInt32.ofNat newLen
        let trimmed := sliceBytes tail 0 (tail.size - 7)
        let t0 := trimmed.set! 16 2
        let t1 := t0.set! 23 (u &&& 0xFF).toUInt8
        let t2 := t1.set! 24 ((u >>> 8) &&& 0xFF).toUInt8
        let t3 := t2.set! 25 ((u >>> 16) &&& 0xFF).toUInt8
        t3.set! 26 ((u >>> 24) &&& 0xFF).toUInt8
      else tail
    | none => tail
  else tail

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
      let ctx := mkInlineCtx l
      let ll : IxCC.Rt.Rc.Array.ListLayout := {}
      let varsMap := buildNestedWidthMap inp.varsWidths
      let retsMap := IxCC.Src.NatMap.ofList inp.retsWidths
      let chkMap := buildNestedSetMap inp.checkedVars
      let varsArr := denseMapToArray ctx.sourceCount .leaf varsMap ctx.sourceCount 0
        (Array.mkEmpty ctx.sourceCount)
      let retsArr := denseOptMapToArray ctx.sourceCount retsMap ctx.sourceCount 0
        (Array.mkEmpty ctx.sourceCount)
      let chkArr := denseMapToArray ctx.sourceCount .leaf chkMap ctx.sourceCount 0
        (Array.mkEmpty ctx.sourceCount)
      let rtables := buildRawTablesFromMaps ctx consumed varsArr retsArr chkArr
      let named := consumed.exports.zipIdx.map fun (f, i) =>
        (f, IxCC.Rt.Lower.symbolOf ((inp.names[i]?).getD s!"root{i}"))
      let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
      let libSet := inp.slowLib.foldl IxCC.Src.NatSet.insert .leaf
      let slow : IxCC.Rt.NatCells.NatSlow :=
        { entry := fun op => inp.slowEntries.lookup op
          library := libSet.contains
          inc := some ctx.incWrapper
          dec := some ctx.decWrapper
          freeLeaf := some (ctx.arrBase + 117)
          unique := some (ctx.arrBase + 115) }
      let rawFuncsRes : Except String (List IxCC.Lir.Func) :=
        if inp.useCells then
          let b64Map := buildNestedSetMap inp.bounded64
          let b63Map := buildNestedSetMap inp.bounded63
          let b64Arr := denseMapToArray ctx.sourceCount .leaf b64Map ctx.sourceCount 0
            (Array.mkEmpty ctx.sourceCount)
          let b63Arr := denseMapToArray ctx.sourceCount .leaf b63Map ctx.sourceCount 0
            (Array.mkEmpty ctx.sourceCount)
          let ctables := buildCellTablesFromMaps ctx consumed rtables slow varsArr b64Arr b63Arr
          IxCC.Bootstrap.SelfHost.RtLowerClean.functionsCells ctables consumed (List.range consumed.size)
        else
          IxCC.Bootstrap.SelfHost.RtLowerClean.functions rtables consumed roots (List.range consumed.size)
      match rawFuncsRes with
      | .error e => .error (1, e)
      | .ok rawFuncs =>
        let funcs := IxCC.Cfg.Rc.PtrEq.instrumentFuncs l inp.ptrPlan rawFuncs
        let base : IxCC.Lir.Program :=
          IxCC.Bootstrap.SelfHost.RtLowerClean.splitCriticalEdgesProgramClean
            (finishProgramClean ctx
              (IxCC.Cfg.Rc.ArrayNative.rawProgram l funcs main ll))
        let userRoots := cellsUserRootsClean slow roots
        let program0 :=
          if inp.useCells then IxCC.Cfg.Rc.NatCells.wrapRoots l consumed userRoots base else base
        let rootsFinal :=
          if inp.useCells then IxCC.Cfg.Rc.NatCells.wrappedRoots base.funcs.size userRoots else roots
        let drop := program0.funcs.size
        let program : IxCC.Lir.Program :=
          { program0 with funcs := program0.funcs.push (IxCC.Cfg.Rc.Public.dropWrapper ctx.decProc) }
        if !(program.main < drop) then
          .error (1, s!"main function {program.main} is missing")
        else
          let wrapRes : Except (UInt8 × String) (IxCC.Lir.Program × Option IxCC.Lir.FunId) :=
            if inp.cmd == 3 then
              match wrapStdinProgramClean ctx inp main drop rootsFinal program with
              | .error e => .error e
              | .ok (program', entryFn) => .ok (program', some entryFn)
            else
              .ok (program, none)
          match wrapRes with
          | .error e => .error e
          | .ok (programFinal, entryFn?) =>
            let mainLimit := if entryFn?.isSome then programFinal.funcs.size else drop
            match checkProgramWithDropClean programFinal drop mainLimit with
            | .error e => .error (1, e)
            | .ok () =>
              let lowered : IxCC.Cfg.Rc.Public.Lowered :=
                { runtime := { program := programFinal, init := ctx.init, natPow := ctx.init + 1,
                               natGcd := ctx.init + 2, roots := rootsFinal }
                  drop }
              let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports lowered.runtime.program
              let inv := IxCC.Lir.Gc.invertMap gcMap
              let nFuncs := compactLir.funcs.size
              let defaultClobbers := IxCC.X86.SysV.callerSaved.toList
              let (envClobbers, reps) :=
                buildRemappedMeta ctx inv defaultClobbers lowered inp.useCells entryFn? nFuncs 0
                  (Array.mkEmpty nFuncs) (Array.mkEmpty nFuncs)
              let outPackTail :=
                if inp.cmd == 2 && !inp.useCells then downgradeCellsArgvTail inp.packTail
                else inp.packTail
              let out : LowerOut :=
                { cmd := inp.cmd
                  flags := inp.flags
                  packTail := outPackTail
                  rootAddr := inp.rootAddr
                  reachedCount := inp.reachedCount
                  useCells := inp.useCells
                  lir := compactLir
                  envAllowRbp := true
                  envClobbers
                  reps }
              let payload := encodeLowerOut out
              .ok (s!"rt+lir: lirFuncs={nFuncs} ptrEq={inp.ptrPlan.length} allowRbp=true wire={payload.size}B", payload)

def stageRtLirRun (req : ByteArray) : ByteArray :=
  match handleRtLir req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

private theorem _realizeEqDefs : True := by
  have _ := @isNatPrimSlowEntry.eq_def
  trivial

end IxCC.Bootstrap.SelfHost.StageRtLir
