import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Cfg.Syntax
import IxCC.Cfg.Rc.PtrEq

/-!
# Clean First-Order `Cfg` + Materialized Lowering Tables Codec (`IxCC.Bootstrap.SelfHost.CfgCodec`)

Lossless binary encoder/decoder for `CfgOut` (`StageArrConsume` → `StageRtLir`).
Carries `consumed : IxCC.Cfg.Program` plus the materialized `ArrLayout` widths, `checkedVars`,
`bounded64`, `bounded63`, `slowEntries`, `slowLib`, and `ptrPlan` so `StageRtLir` reconstructs
`CellTables`/`RawTables` and applies `PtrEq.instrumentFuncs` + `ArrayInline.finishProgram`
with ZERO `Fir.ShapeInfer`, `Own.Plain`, or `Cfg.Rc.ArrayNative.consume`!
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.CfgCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Fir (Var FunId Arg Rep CtorInfo)
open IxCC.Own (Mode Kind PSig Sig)
open IxCC.Cfg

structure CfgOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  names        : List String
  useCells     : Bool
  consumed     : IxCC.Cfg.Program
  slowEntries  : List (IxCC.Lam.Prim × FunId)
  slowLib      : List FunId
  varsWidths   : List (FunId × List (Var × IxCC.Src.Width))
  retsWidths   : List (FunId × IxCC.Src.Width)
  checkedVars  : List (FunId × List Var)
  bounded64    : List (FunId × List Var)
  bounded63    : List (FunId × List Var)
  ptrPlan      : List IxCC.Cfg.Rc.PtrEq.PtrEqEntry
  deriving Inhabited

private def srcWidthCode : IxCC.Src.Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def srcWidthOfCode : UInt8 → Option IxCC.Src.Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def rSrcWidth (b : ByteArray) (off : Nat) : RRes IxCC.Src.Width :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match srcWidthOfCode c with | some w => .ok w o | none => .err "cfg: bad width"

private def wOwnMode (w : WBuf) : Mode → WBuf
  | .owned => w.push 0 | .borrowed false => w.push 1 | .borrowed true => w.push 2

private def rOwnMode (b : ByteArray) (off : Nat) : RRes Mode :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .owned o | .ok 1 o => .ok (.borrowed false) o | .ok 2 o => .ok (.borrowed true) o
  | .ok t _ => .err s!"cfg: bad own mode {t}"

private def wOwnKind (w : WBuf) : Kind → WBuf
  | .shared => w.push 0 | .unique false => w.push 1 | .unique true => w.push 2 | .region => w.push 3

private def rOwnKind (b : ByteArray) (off : Nat) : RRes Kind :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .shared o | .ok 1 o => .ok (.unique false) o
  | .ok 2 o => .ok (.unique true) o | .ok 3 o => .ok .region o
  | .ok t _ => .err s!"cfg: bad own kind {t}"

private def wRep (w : WBuf) : Rep → WBuf
  | .obj => w.push 0 | .tobj => w.push 1 | .word => w.push 2 | .erased => w.push 3

private def rRep (b : ByteArray) (off : Nat) : RRes Rep :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .obj o | .ok 1 o => .ok .tobj o | .ok 2 o => .ok .word o | .ok 3 o => .ok .erased o
  | .ok t _ => .err s!"cfg: bad rep {t}"

private def wPSig (w : WBuf) (p : PSig) : WBuf :=
  wRep (wOwnKind (wOwnMode w p.mode) p.kind) p.rep

private def rPSig (b : ByteArray) (off : Nat) : RRes PSig :=
  match rOwnMode b off with
  | .err e => .err e | .ok mode o1 => match rOwnKind b o1 with
  | .err e => .err e | .ok kind o2 => match rRep b o2 with
  | .err e => .err e | .ok rep o3 => .ok { mode, kind, rep } o3

private def wSig (w : WBuf) (s : Sig) : WBuf :=
  wOwnKind (wList wPSig w s.params) s.result

private def rSig (b : ByteArray) (off : Nat) : RRes Sig :=
  match rList rPSig b off with
  | .err e => .err e | .ok params o1 => match rOwnKind b o1 with
  | .err e => .err e | .ok result o2 => .ok { params, result } o2

private def wFirCtorInfo (w : WBuf) (c : CtorInfo) : WBuf :=
  wList wOwnKind (wNat64 (wNat64 (wNat64 (wCtorKey w c.key) c.tag) c.nobj) c.nscalar) c.fieldKinds

private def rFirCtorInfo (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes CtorInfo :=
  match rCtorKey b keyFuel off with
  | .err e => .err e | .ok key o1 => match rNat64 b o1 with
  | .err e => .err e | .ok tag o2 => match rNat64 b o2 with
  | .err e => .err e | .ok nobj o3 => match rNat64 b o3 with
  | .err e => .err e | .ok nscalar o4 => match rList rOwnKind b o4 with
  | .err e => .err e | .ok fieldKinds o5 =>
    .ok { key, tag, nobj, nscalar, fieldKinds } o5

private def wFirArg (w : WBuf) : Arg → WBuf
  | .var x => wNat64 (w.push 0) x
  | .lit l => wLit (w.push 1) l
  | .erased => w.push 2

private def rFirArg (b : ByteArray) (off : Nat) : RRes Arg :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok x o1 => .ok (.var x) o1
  | .ok 1 o => match rLit b o with | .err e => .err e | .ok l o1 => .ok (.lit l) o1
  | .ok 2 o => .ok .erased o
  | .ok t _ => .err s!"cfg: bad arg tag {t}"

private def wFirRhs (w : WBuf) : IxCC.Fir.Rhs → WBuf
  | .arg a => wFirArg (w.push 0) a
  | .ctor c as => wList wFirArg (wFirCtorInfo (w.push 1) c) as
  | .proj x c i => wNat64 (wCtorKey (wNat64 (w.push 2) x) c) i
  | .prim op as => wList wFirArg (wPrim (w.push 3) op) as
  | .call f as => wList wFirArg (wNat64 (w.push 4) f) as

private def rFirRhs (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes IxCC.Fir.Rhs :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rFirArg b o with | .err e => .err e | .ok a o1 => .ok (.arg a) o1
  | .ok 1 o =>
    match rFirCtorInfo b keyFuel o with
    | .err e => .err e | .ok c o1 => match rList rFirArg b o1 with
    | .err e => .err e | .ok as o2 => .ok (.ctor c as) o2
  | .ok 2 o =>
    match rNat64 b o with
    | .err e => .err e | .ok x o1 => match rCtorKey b keyFuel o1 with
    | .err e => .err e | .ok c o2 => match rNat64 b o2 with
    | .err e => .err e | .ok i o3 => .ok (.proj x c i) o3
  | .ok 3 o =>
    match rPrim b o with
    | .err e => .err e | .ok op o1 => match rList rFirArg b o1 with
    | .err e => .err e | .ok as o2 => .ok (.prim op as) o2
  | .ok 4 o =>
    match rNat64 b o with
    | .err e => .err e | .ok f o1 => match rList rFirArg b o1 with
    | .err e => .err e | .ok as o2 => .ok (.call f as) o2
  | .ok t _ => .err s!"cfg: bad fir rhs tag {t}"

private def wOwnRhs (w : WBuf) : IxCC.Own.Rhs → WBuf
  | .fir r => wFirRhs (w.push 0) r
  | .alloc c as k => wOwnKind (wList wFirArg (wFirCtorInfo (w.push 1) c) as) k
  | .proj x c i => wNat64 (wCtorKey (wNat64 (w.push 2) x) c) i

private def rOwnRhs (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes IxCC.Own.Rhs :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rFirRhs b keyFuel o with | .err e => .err e | .ok r o1 => .ok (.fir r) o1
  | .ok 1 o =>
    match rFirCtorInfo b keyFuel o with
    | .err e => .err e | .ok c o1 => match rList rFirArg b o1 with
    | .err e => .err e | .ok as o2 => match rOwnKind b o2 with
    | .err e => .err e | .ok k o3 => .ok (.alloc c as k) o3
  | .ok 2 o =>
    match rNat64 b o with
    | .err e => .err e | .ok x o1 => match rCtorKey b keyFuel o1 with
    | .err e => .err e | .ok c o2 => match rNat64 b o2 with
    | .err e => .err e | .ok i o3 => .ok (.proj x c i) o3
  | .ok t _ => .err s!"cfg: bad own rhs tag {t}"

private def wInstr (w : WBuf) : Instr → WBuf
  | .bind x r => wOwnRhs (wNat64 w x) r

private def rInstr (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes Instr :=
  match rNat64 b off with
  | .err e => .err e | .ok x o1 => match rOwnRhs b keyFuel o1 with
  | .err e => .err e | .ok r o2 => .ok (.bind x r) o2

private def wEdge (w : WBuf) (e : Edge) : WBuf :=
  wBool (wList wFirArg (wNat64 w e.target) e.args) e.back

private def rEdge (b : ByteArray) (off : Nat) : RRes Edge :=
  match rNat64 b off with
  | .err e => .err e | .ok target o1 => match rList rFirArg b o1 with
  | .err e => .err e | .ok args o2 => match rBool b o2 with
  | .err e => .err e | .ok back o3 => .ok { target, args, back } o3

private def wPair {α β : Type} (fa : WBuf → α → WBuf) (fb : WBuf → β → WBuf)
    (w : WBuf) (p : α × β) : WBuf := fb (fa w p.1) p.2

private def rPair {α β : Type} (fa : ByteArray → Nat → RRes α) (fb : ByteArray → Nat → RRes β)
    (b : ByteArray) (off : Nat) : RRes (α × β) :=
  match fa b off with
  | .err e => .err e | .ok a o1 => match fb b o1 with
  | .err e => .err e | .ok x o2 => .ok (a, x) o2

private def wTerm (w : WBuf) : Term → WBuf
  | .jump e => wEdge (w.push 0) e
  | .switch x alts d => wOption wEdge (wList (wPair wCtorKey wEdge) (wNat64 (w.push 1) x) alts) d
  | .ret a => wFirArg (w.push 2) a
  | .tcall f as => wList wFirArg (wNat64 (w.push 3) f) as
  | .trap => w.push 4

private def rTerm (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes Term :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rEdge b o with | .err e => .err e | .ok e o1 => .ok (.jump e) o1
  | .ok 1 o =>
    match rNat64 b o with
    | .err e => .err e | .ok x o1 => match rList (rPair (rCtorKey · keyFuel ·) rEdge) b o1 with
    | .err e => .err e | .ok alts o2 => match rOption rEdge b o2 with
    | .err e => .err e | .ok d o3 => .ok (.switch x alts d) o3
  | .ok 2 o => match rFirArg b o with | .err e => .err e | .ok a o1 => .ok (.ret a) o1
  | .ok 3 o =>
    match rNat64 b o with
    | .err e => .err e | .ok f o1 => match rList rFirArg b o1 with
    | .err e => .err e | .ok as o2 => .ok (.tcall f as) o2
  | .ok 4 o => .ok .trap o
  | .ok t _ => .err s!"cfg: bad term tag {t}"

private def wBlock (w : WBuf) (blk : Block) : WBuf :=
  wTerm (wList wInstr (wList (wPair wNat64 wPSig) w blk.params) blk.body) blk.term

private def rBlock (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes Block :=
  match rList (rPair rNat64 rPSig) b off with
  | .err e => .err e | .ok params o1 => match rList (rInstr · keyFuel ·) b o1 with
  | .err e => .err e | .ok body o2 => match rTerm b keyFuel o2 with
  | .err e => .err e | .ok term o3 => .ok { params, body, term } o3

def wCfgFunPair (w : WBuf) (p : FunId × Fun) : WBuf :=
  let fd := p.2
  wNat64 (wBool (wList wBlock (wSig (wGKey (wNat64 w p.1) fd.key) fd.sig) fd.blocks) fd.regionFrame) fd.vars

def rCfgFunPair (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes (FunId × Fun) :=
  match rNat64 b off with
  | .err e => .err e | .ok f o1 => match rGKey b keyFuel o1 with
  | .err e => .err e | .ok key o2 => match rSig b o2 with
  | .err e => .err e | .ok sig o3 => match rList (rBlock · keyFuel ·) b o3 with
  | .err e => .err e | .ok blocks o4 => match rBool b o4 with
  | .err e => .err e | .ok regionFrame o5 => match rNat64 b o5 with
  | .err e => .err e | .ok vars o6 =>
    .ok (f, { key, sig, blocks, regionFrame, vars }) o6

def wPtrEqEntry (w : WBuf) (e : IxCC.Cfg.Rc.PtrEq.PtrEqEntry) : WBuf :=
  let w := wNat64 w e.fid
  let w := wNat64 w e.prefixLen
  let w := wCtorKey w e.trueCtor
  let w := wNat64 w e.trueTag
  let w := wList wNat64 w e.ownedTaggedIdx
  wBool w e.hasSelfTail

def rPtrEqEntry (b : ByteArray) (keyFuel : Nat) (off : Nat) :
    RRes IxCC.Cfg.Rc.PtrEq.PtrEqEntry :=
  match rNat64 b off with
  | .err e => .err e | .ok fid o1 => match rNat64 b o1 with
  | .err e => .err e | .ok prefixLen o2 => match rCtorKey b keyFuel o2 with
  | .err e => .err e | .ok trueCtor o3 => match rNat64 b o3 with
  | .err e => .err e | .ok trueTag o4 => match rList rNat64 b o4 with
  | .err e => .err e | .ok ownedTaggedIdx o5 => match rBool b o5 with
  | .err e => .err e | .ok hasSelfTail o6 =>
    .ok { fid, prefixLen, trueCtor, trueTag, ownedTaggedIdx, hasSelfTail } o6

def encodeCfgOut (o : CfgOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wList wString w o.names
  let w := wBool w o.useCells
  let w := wList wCfgFunPair w o.consumed.funList
  let w := wNat64 w o.consumed.size
  let w := wList wNat64 w o.consumed.exports
  let w := wList wLamCtorInfo w o.consumed.ctors
  let w := wLamKnown w o.consumed.known
  let w := wList (wPair wPrim wNat64) w o.slowEntries
  let w := wList wNat64 w o.slowLib
  let w := wList (wPair wNat64 (wList (wPair wNat64 fun w wd => w.push (srcWidthCode wd)))) w o.varsWidths
  let w := wList (wPair wNat64 fun w wd => w.push (srcWidthCode wd)) w o.retsWidths
  let w := wList (wPair wNat64 (wList wNat64)) w o.checkedVars
  let w := wList (wPair wNat64 (wList wNat64)) w o.bounded64
  let w := wList (wPair wNat64 (wList wNat64)) w o.bounded63
  wList wPtrEqEntry w o.ptrPlan

def decodeCfgOut (b : ByteArray) : Except String CfgOut :=
  let keyFuel := 256
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rBytes b o3 with
  | .err e => .error e | .ok rootAddr o4 => match rNat64 b o4 with
  | .err e => .error e | .ok reachedCount o5 => match rList rString b o5 with
  | .err e => .error e | .ok names o6 => match rBool b o6 with
  | .err e => .error e | .ok useCells o7 => match rList (rCfgFunPair · keyFuel ·) b o7 with
  | .err e => .error e | .ok fs o8 => match rNat64 b o8 with
  | .err e => .error e | .ok size o9 => match rList rNat64 b o9 with
  | .err e => .error e | .ok exports o10 => match rList (rLamCtorInfo · keyFuel ·) b o10 with
  | .err e => .error e | .ok ctors o11 => match rLamKnown b keyFuel o11 with
  | .err e => .error e | .ok known o12 => match rList (rPair rPrim rNat64) b o12 with
  | .err e => .error e | .ok slowEntries o13 => match rList rNat64 b o13 with
  | .err e => .error e | .ok slowLib o14 => match rList (rPair rNat64 (rList (rPair rNat64 rSrcWidth))) b o14 with
  | .err e => .error e | .ok varsWidths o15 => match rList (rPair rNat64 rSrcWidth) b o15 with
  | .err e => .error e | .ok retsWidths o16 => match rList (rPair rNat64 (rList rNat64)) b o16 with
  | .err e => .error e | .ok checkedVars o17 => match rList (rPair rNat64 (rList rNat64)) b o17 with
  | .err e => .error e | .ok bounded64 o18 => match rList (rPair rNat64 (rList rNat64)) b o18 with
  | .err e => .error e | .ok bounded63 o19 => match rList (rPtrEqEntry · keyFuel ·) b o19 with
  | .err e => .error e | .ok ptrPlan o20 =>
    if o20 != b.size then .error s!"cfg: trailing bytes ({b.size - o20})"
    else
      let consumed : IxCC.Cfg.Program :=
        { funs := IxCC.Src.NatMap.ofList fs, size, exports, ctors, known }
    .ok { cmd, flags, packTail, rootAddr, reachedCount, names, useCells, consumed,
          slowEntries, slowLib, varsWidths, retsWidths, checkedVars, bounded64, bounded63,
          ptrPlan }

end IxCC.Bootstrap.SelfHost.CfgCodec
