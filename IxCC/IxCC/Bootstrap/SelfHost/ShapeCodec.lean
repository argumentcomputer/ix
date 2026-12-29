import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Cfg.Rc.Raw

/-!
# Self-Hosted Compiler Wire Codec: Boxed FIR + Verified `ArrLayout` (`BoxedShapeOut`)

Lossless first-order binary codec for `IxCC.Shape.Shape`, `IxCC.Fir.Shape.ShapeCert`, and
`IxCC.Cfg.Rc.Raw.ArrLayout`, separating `StageShapeBox` (`IxCC.Fir.ShapeInfer`) cleanly from
both `StageOwnPlan` (`Own.Plain.Live` + `Cfg.Rc.generate`) and `StageArrConsume`
(`ArrayNative.consumeAll` + `NatCells`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.ShapeCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Bootstrap.SelfHost.FirCodec

structure BoxedShapeOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  names        : List String
  useCells     : Bool
  fir          : IxCC.Fir.Program
  slowEntries  : List (IxCC.Lam.Prim × IxCC.Fir.FunId)
  arrL         : IxCC.Cfg.Rc.Raw.ArrLayout

private def wPair {α β : Type} (fa : WBuf → α → WBuf) (fb : WBuf → β → WBuf)
    (w : WBuf) (p : α × β) : WBuf := fb (fa w p.1) p.2

private def rPair {α β : Type} (fa : ByteArray → Nat → RRes α) (fb : ByteArray → Nat → RRes β)
    (b : ByteArray) (off : Nat) : RRes (α × β) :=
  match fa b off with
  | .err e => .err e | .ok a o1 => match fb b o1 with
  | .err e => .err e | .ok x o2 => .ok (a, x) o2

private def srcWidthCode : IxCC.Src.Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def srcWidthOfCode : UInt8 → Option IxCC.Src.Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def wSrcWidth (w : WBuf) (wd : IxCC.Src.Width) : WBuf := w.push (srcWidthCode wd)

private def rSrcWidth (b : ByteArray) (off : Nat) : RRes IxCC.Src.Width :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match srcWidthOfCode c with | some wd => .ok wd o | none => .err "shape: bad width"

private def wShape (w : WBuf) : IxCC.Shape.Shape → WBuf
  | .nat => w.push 0
  | .enum ind => wNat64 (w.push 1) ind
  | .data d => wNat64 (w.push 2) d
  | .irr => w.push 3
  | .fn a b => wShape (wShape (w.push 4) a) b
  | .inter a b => wShape (wShape (w.push 5) a) b
  | .any => w.push 6
  | .natLt bound => wBigNat (w.push 7) bound
  | .arr elem len => wOption wNat64 (wShape (w.push 8) elem) len
  | .word wd => wSrcWidth (w.push 9) wd

private def rShape (b : ByteArray) : Nat → Nat → RRes IxCC.Shape.Shape
  | 0, _ => .err "shape: fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => .ok .nat o
    | .ok 1 o => match rNat64 b o with | .err e => .err e | .ok ind o1 => .ok (.enum ind) o1
    | .ok 2 o => match rNat64 b o with | .err e => .err e | .ok d o1 => .ok (.data d) o1
    | .ok 3 o => .ok .irr o
    | .ok 4 o =>
      match rShape b fuel o with
      | .err e => .err e | .ok a o1 => match rShape b fuel o1 with
      | .err e => .err e | .ok c o2 => .ok (.fn a c) o2
    | .ok 5 o =>
      match rShape b fuel o with
      | .err e => .err e | .ok a o1 => match rShape b fuel o1 with
      | .err e => .err e | .ok c o2 => .ok (.inter a c) o2
    | .ok 6 o => .ok .any o
    | .ok 7 o => match rBigNat b o with | .err e => .err e | .ok bd o1 => .ok (.natLt bd) o1
    | .ok 8 o =>
      match rShape b fuel o with
      | .err e => .err e | .ok elem o1 => match rOption rNat64 b o1 with
      | .err e => .err e | .ok len o2 => .ok (.arr elem len) o2
    | .ok 9 o => match rSrcWidth b o with | .err e => .err e | .ok wd o1 => .ok (.word wd) o1
    | .ok t _ => .err s!"shape: bad tag {t}"

private def wFunShapes (w : WBuf) (fs : IxCC.Fir.Shape.FunShapes) : WBuf :=
  let w := wList wShape w fs.params
  let w := wShape w fs.ret
  let w := wList (wPair wNat64 wShape) w fs.vars.toList
  wList (wPair wNat64 (wList wShape)) w fs.joins.toList

private def rFunShapes (b : ByteArray) (fuel : Nat) (off : Nat) : RRes IxCC.Fir.Shape.FunShapes :=
  match rList (rShape · fuel ·) b off with
  | .err e => .err e | .ok params o1 => match rShape b fuel o1 with
  | .err e => .err e | .ok ret o2 => match rList (rPair rNat64 (rShape · fuel ·)) b o2 with
  | .err e => .err e | .ok vars o3 => match rList (rPair rNat64 (rList (rShape · fuel ·))) b o3 with
  | .err e => .err e | .ok joins o4 =>
    .ok { params, ret, vars := IxCC.Src.NatMap.ofList vars,
          joins := IxCC.Src.NatMap.ofList joins } o4

private def wDataDecl (w : WBuf) (dd : IxCC.Shape.DataDecl IxCC.Key.CtorKey) : WBuf :=
  let w := wNat64 w dd.ind
  let w := wList wShape w dd.params
  let w := wList (wPair wCtorKey (wList wShape)) w dd.ctors
  wBool w dd.struct

private def rDataDecl (b : ByteArray) (keyFuel shapeFuel : Nat) (off : Nat) :
    RRes (IxCC.Shape.DataDecl IxCC.Key.CtorKey) :=
  match rNat64 b off with
  | .err e => .err e | .ok ind o1 => match rList (rShape · shapeFuel ·) b o1 with
  | .err e => .err e | .ok params o2 =>
    match rList (rPair (rCtorKey · keyFuel ·) (rList (rShape · shapeFuel ·))) b o2 with
  | .err e => .err e | .ok ctors o3 => match rBool b o3 with
  | .err e => .err e | .ok struct o4 => .ok { ind, params, ctors, struct, ls := [] } o4

def wArrLayout (w : WBuf) (arrL : IxCC.Cfg.Rc.Raw.ArrLayout) : WBuf :=
  let w := wList (wPair wNat64 wFunShapes) w arrL.cert.funs.toList
  let w := wList wDataDecl w arrL.cert.datas
  let w := wList (wPair wNat64 (wList wCtorKey)) w arrL.cert.enums
  let w := wList (wPair wNat64 (wList (wPair wNat64 wSrcWidth))) w
    (arrL.vars.toList.map fun (f, vm) => (f, vm.toList))
  wList (wPair wNat64 wSrcWidth) w arrL.rets.toList

def rArrLayout (b : ByteArray) (keyFuel shapeFuel : Nat) (off : Nat) :
    RRes IxCC.Cfg.Rc.Raw.ArrLayout :=
  match rList (rPair rNat64 (rFunShapes · shapeFuel ·)) b off with
  | .err e => .err e | .ok funs o1 =>
    match rList (rDataDecl · keyFuel shapeFuel ·) b o1 with
  | .err e => .err e | .ok datas o2 =>
    match rList (rPair rNat64 (rList (rCtorKey · keyFuel ·))) b o2 with
  | .err e => .err e | .ok enums o3 =>
    match rList (rPair rNat64 (rList (rPair rNat64 rSrcWidth))) b o3 with
  | .err e => .err e | .ok varsList o4 =>
    match rList (rPair rNat64 rSrcWidth) b o4 with
  | .err e => .err e | .ok retsList o5 =>
    let cert : IxCC.Fir.Shape.ShapeCert :=
      { funs := IxCC.Src.NatMap.ofList funs, datas, enums }
    let vars := IxCC.Src.NatMap.ofList (varsList.map fun (f, vm) => (f, IxCC.Src.NatMap.ofList vm))
    let rets := IxCC.Src.NatMap.ofList retsList
    .ok { cert, vars, rets } o5

def encodeBoxedShapeOut (o : BoxedShapeOut) : ByteArray :=
  let firEnc := encodeFirOut
    { cmd := o.cmd, flags := o.flags, packTail := o.packTail, rootAddr := o.rootAddr
      reachedCount := o.reachedCount, names := o.names, nUser := 0, natEntries := [],
      natDiags := [], fir := o.fir }
  let w := wEmpty 65536
  let w := wBytes w firEnc
  let w := wBool w o.useCells
  let w := wList (wPair wPrim wNat64) w o.slowEntries
  wArrLayout w o.arrL

def decodeBoxedShapeOut (b : ByteArray) : Except String BoxedShapeOut :=
  let keyFuel := 256
  let shapeFuel := 256
  match rBytes b 0 with
  | .err e => .error e | .ok firEnc o1 =>
    match decodeFirOut firEnc with
    | .error e => .error e
    | .ok f =>
      match rBool b o1 with
      | .err e => .error e | .ok useCells o2 => match rList (rPair rPrim rNat64) b o2 with
      | .err e => .error e | .ok slowEntries o3 => match rArrLayout b keyFuel shapeFuel o3 with
      | .err e => .error e | .ok arrL o4 =>
        if o4 != b.size then .error s!"shape: trailing bytes ({b.size - o4})"
        else
          .ok { cmd := f.cmd, flags := f.flags, packTail := f.packTail, rootAddr := f.rootAddr
                reachedCount := f.reachedCount, names := f.names, useCells, fir := f.fir
                slowEntries, arrL }

end IxCC.Bootstrap.SelfHost.ShapeCodec
