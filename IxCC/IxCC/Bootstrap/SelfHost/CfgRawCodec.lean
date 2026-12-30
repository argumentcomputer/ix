import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Bootstrap.SelfHost.ShapeCodec
import IxCC.Bootstrap.SelfHost.CfgCodec
import IxCC.Own.Plain.Program
import IxCC.Cfg.Rc.Syntax
import IxCC.Cfg.Rc.ArrayUniq

/-!
# Self-Hosted Compiler Wire Codec: Pre-Consumption RC CFG (`CfgRawOut`)

Lossless binary codec between `StageOwnPlan` and `StageArrConsume`:
carries `fir`, `useCells`, `slowEntries`, `arrL`, `rcProg : IxCC.Cfg.Rc.Program`,
`uniqSets : IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets`, and `borrows : IxCC.Own.Plain.BorrowSigs`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.CfgRawCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Bootstrap.SelfHost.FirCodec
open IxCC.Bootstrap.SelfHost.ShapeCodec
open IxCC.Bootstrap.SelfHost.CfgCodec

structure CfgRawOut where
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
  rcProg       : IxCC.Cfg.Rc.Program
  uniqSets     : IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets
  borrows      : IxCC.Own.Plain.BorrowSigs
  ptrPlan      : List IxCC.Cfg.Rc.PtrEq.PtrEqEntry

private def wPair {α β : Type} (fa : WBuf → α → WBuf) (fb : WBuf → β → WBuf)
    (w : WBuf) (p : α × β) : WBuf := fb (fa w p.1) p.2

private def rPair {α β : Type} (fa : ByteArray → Nat → RRes α) (fb : ByteArray → Nat → RRes β)
    (b : ByteArray) (off : Nat) : RRes (α × β) :=
  match fa b off with
  | .err e => .err e | .ok a o1 => match fb b o1 with
  | .err e => .err e | .ok x o2 => .ok (a, x) o2

private def wAction (w : WBuf) : IxCC.Cfg.Rc.Action → WBuf
  | .inc x n => wNat64 (wNat64 (w.push 0) x) n
  | .dec x => wNat64 (w.push 1) x

private def rAction (b : ByteArray) (off : Nat) : RRes IxCC.Cfg.Rc.Action :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rNat64 b o with
    | .err e => .err e | .ok x o1 => match rNat64 b o1 with
    | .err e => .err e | .ok n o2 => .ok (.inc x n) o2
  | .ok 1 o =>
    match rNat64 b o with
    | .err e => .err e | .ok x o1 => .ok (.dec x) o1
  | .ok t _ => .err s!"cfgraw: bad action tag {t}"

private def wActionTable (w : WBuf) (t : IxCC.Cfg.Rc.ActionTable) : WBuf :=
  wList (wPair wNat64 wAction) w t.toList

private def rActionTable (b : ByteArray) (off : Nat) : RRes IxCC.Cfg.Rc.ActionTable :=
  match rList (rPair rNat64 rAction) b off with
  | .err e => .err e | .ok xs o1 => .ok (IxCC.Src.NatMap.ofList xs) o1

private def wUniqSetMap (w : WBuf) (m : IxCC.Cfg.Rc.ArrayUniq.UniqSetMap) : WBuf :=
  wList (wPair wNat64 wBool) w m.toList

private def rUniqSetMap (b : ByteArray) (off : Nat) : RRes IxCC.Cfg.Rc.ArrayUniq.UniqSetMap :=
  match rList (rPair rNat64 rBool) b off with
  | .err e => .err e | .ok xs o1 => .ok (IxCC.Src.NatMap.ofList xs) o1

private def wBorrows (w : WBuf) (bs : IxCC.Own.Plain.BorrowSigs) : WBuf :=
  wList (wPair wNat64 (wList wBool)) w bs.toList

private def rBorrows (b : ByteArray) (off : Nat) : RRes IxCC.Own.Plain.BorrowSigs :=
  match rList (rPair rNat64 (rList rBool)) b off with
  | .err e => .err e | .ok xs o1 => .ok (IxCC.Src.NatMap.ofList xs) o1

def encodeCfgRawOut (o : CfgRawOut) : ByteArray :=
  let firEnc := encodeFirOut
    { cmd := o.cmd, flags := o.flags, packTail := o.packTail, rootAddr := o.rootAddr
      reachedCount := o.reachedCount, names := o.names, nUser := 0, natEntries := [],
      natDiags := [], fir := o.fir }
  let w := wEmpty 65536
  let w := wBytes w firEnc
  let w := wBool w o.useCells
  let w := wList (wPair wPrim wNat64) w o.slowEntries
  let w := wArrLayout w o.arrL
  let w := wList wCfgFunPair w o.rcProg.base.funList
  let w := wNat64 w o.rcProg.base.size
  let w := wList wNat64 w o.rcProg.base.exports
  let w := wList wLamCtorInfo w o.rcProg.base.ctors
  let w := wLamKnown w o.rcProg.base.known
  let w := wList (wPair wNat64 wActionTable) w o.rcProg.actions.toList
  let w := wList (wPair wNat64 (wList wNat64)) w o.rcProg.raw.vars.toList
  let w := wList wNat64 w o.rcProg.raw.rets
  let w := wList (wPair wNat64 wUniqSetMap) w o.uniqSets.sets.toList
  let w := wList (wPair wNat64 wUniqSetMap) w o.uniqSets.decs.toList
  let w := wBorrows w o.borrows
  wList wPtrEqEntry w o.ptrPlan

def decodeCfgRawOut (b : ByteArray) : Except String CfgRawOut :=
  let keyFuel := 256
  match rBytes b 0 with
  | .err e => .error e | .ok firEnc o1 =>
    match decodeFirOut firEnc with
    | .error e => .error e
    | .ok f =>
      match rBool b o1 with
      | .err e => .error e | .ok useCells o2 => match rList (rPair rPrim rNat64) b o2 with
      | .err e => .error e | .ok slowEntries o3 => match rArrLayout b keyFuel 256 o3 with
      | .err e => .error e | .ok arrL o3b => match rList (rCfgFunPair · keyFuel ·) b o3b with
      | .err e => .error e | .ok fs o4 => match rNat64 b o4 with
      | .err e => .error e | .ok size o5 => match rList rNat64 b o5 with
      | .err e => .error e | .ok exports o6 => match rList (rLamCtorInfo · keyFuel ·) b o6 with
      | .err e => .error e | .ok ctors o7 => match rLamKnown b keyFuel o7 with
      | .err e => .error e | .ok known o8 => match rList (rPair rNat64 rActionTable) b o8 with
      | .err e => .error e | .ok actions o9 => match rList (rPair rNat64 (rList rNat64)) b o9 with
      | .err e => .error e | .ok rawVars o10 => match rList rNat64 b o10 with
      | .err e => .error e | .ok rawRets o11 => match rList (rPair rNat64 rUniqSetMap) b o11 with
      | .err e => .error e | .ok uniqSets o12 => match rList (rPair rNat64 rUniqSetMap) b o12 with
      | .err e => .error e | .ok uniqDecs o13 => match rBorrows b o13 with
      | .err e => .error e | .ok borrows o14 => match rList (rPtrEqEntry · keyFuel ·) b o14 with
      | .err e => .error e | .ok ptrPlan o15 =>
        if o15 != b.size then .error s!"cfgraw: trailing bytes ({b.size - o15})"
        else
          let base : IxCC.Cfg.Program :=
            { funs := IxCC.Src.NatMap.ofList fs, size, exports, ctors, known }
          let rcProg : IxCC.Cfg.Rc.Program :=
            { base
              actions := IxCC.Src.NatMap.ofList actions
              raw := { vars := IxCC.Src.NatMap.ofList rawVars, rets := rawRets } }
          .ok { cmd := f.cmd, flags := f.flags, packTail := f.packTail, rootAddr := f.rootAddr
                reachedCount := f.reachedCount, names := f.names, useCells, fir := f.fir
                slowEntries, arrL, rcProg
                uniqSets := { sets := IxCC.Src.NatMap.ofList uniqSets
                              decs := IxCC.Src.NatMap.ofList uniqDecs }
                borrows, ptrPlan }

end IxCC.Bootstrap.SelfHost.CfgRawCodec
