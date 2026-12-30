import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Fir.Syntax

/-!
# Clean First-Order `Fir` Codec (`IxCC.Bootstrap.SelfHost.FirCodec`)

Lossless binary encoder/decoder for `FirOut` (Stage 4 `StageDefunFir` → Stage 5 `StageOwnCfg`):
- `cmd`, `flags`, `packTail`, `rootAddr`, `reachedCount`, `names`, `nUser`
- `natEntries : List Lam.Prim`, `natDiags : List (Option Lam.Prim × String)`
- `fir : IxCC.Fir.Program` (raw `Fir` from `Fir.lowerArr`, before `NatCells.Box` / `ShapeInfer`)
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.FirCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Fir
open IxCC.Own (Kind)
open IxCC.Ixon.V3 (BinderMode ResultMode LetMode)

structure FirOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  names        : List String
  nUser        : Nat
  natEntries   : List IxCC.Lam.Prim
  natDiags     : List (Option IxCC.Lam.Prim × String)
  fir          : IxCC.Fir.Program
  deriving Inhabited

/-! ## Encoders -/

private def wOwnKind (w : WBuf) : Kind → WBuf
  | .shared => w.push 0
  | .unique false => w.push 1
  | .unique true => w.push 2
  | .region => w.push 3

private def wFirCtorInfo (w : WBuf) (c : CtorInfo) : WBuf :=
  let w := wCtorKey w c.key
  let w := wNat64 w c.tag
  let w := wNat64 w c.nobj
  let w := wNat64 w c.nscalar
  wList wOwnKind w c.fieldKinds

private def wRep (w : WBuf) : Rep → WBuf
  | .obj => w.push 0 | .tobj => w.push 1 | .word => w.push 2 | .erased => w.push 3

private def wFirArg (w : WBuf) : Arg → WBuf
  | .var x => wNat64 (w.push 0) x
  | .lit l => wLit (w.push 1) l
  | .erased => w.push 2

private def wFirRhs (w : WBuf) : Rhs → WBuf
  | .arg a => wFirArg (w.push 0) a
  | .ctor c as => wList wFirArg (wFirCtorInfo (w.push 1) c) as
  | .proj x c i => wNat64 (wCtorKey (wNat64 (w.push 2) x) c) i
  | .prim op as => wList wFirArg (wPrim (w.push 3) op) as
  | .call f as => wList wFirArg (wNat64 (w.push 4) f) as

private def codeIsTrap : Code → Bool
  | .trap => true
  | _ => false

mutual

private def wCode (w : WBuf) (c : Code) : WBuf :=
  if codeIsTrap c then w.push 6
  else
    match c with
    | .bind x rhs k => wCode (wFirRhs (wNat64 (w.push 0) x) rhs) k
    | .jp j ps rec b k =>
      let w := wNat64 (w.push 1) j
      let w := wList wNat64 w ps
      let w := wBool w rec
      wCode (wCode w b) k
    | .jmp j as => wList wFirArg (wNat64 (w.push 2) j) as
    | .case x alts d =>
      let w := wNat64 (w.push 3) x
      let w := wAltElems (wNat64 w alts.length) alts
      match d with
      | none => w.push 0
      | some dc => wCode (w.push 1) dc
    | .ret a => wFirArg (w.push 4) a
    | .tcall f as => wList wFirArg (wNat64 (w.push 5) f) as
    | .trap => w

private def wAltElems (w : WBuf) : List Alt → WBuf
  | [] => w
  | .mk k body :: rest => wAltElems (wCode (wCtorKey w k) body) rest

end

private def wParam (w : WBuf) (p : Var × Rep) : WBuf :=
  wRep (wNat64 w p.1) p.2

private def wLetContract (w : WBuf) (p : Var × LetMode) : WBuf :=
  wLetMode (wNat64 w p.1) p.2

private def wFunPair (w : WBuf) (p : FunId × Fun) : WBuf :=
  let fd := p.2
  let w := wNat64 w p.1
  let w := wGKey w fd.key
  let w := wList wParam w fd.params
  let w := wCode w fd.body
  let w := wResultMode w fd.result
  let w := wList wBinderMode w fd.contracts
  let w := wList wLetContract w fd.letContracts
  let w := wNat64 w fd.vars
  wNat64 w fd.joins

private def wDiag (w : WBuf) (d : Option IxCC.Lam.Prim × String) : WBuf :=
  wString (wOption wPrim w d.1) d.2

def encodeFirOut (o : FirOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wList wString w o.names
  let w := wNat64 w o.nUser
  let w := wList wPrim w o.natEntries
  let w := wList wDiag w o.natDiags
  let w := wList wFunPair w o.fir.funList
  let w := wNat64 w o.fir.size
  let w := wList wNat64 w o.fir.exports
  let w := wList wLamCtorInfo w o.fir.ctors
  wLamKnown w o.fir.known

/-! ## Decoders -/

private def rOwnKind (b : ByteArray) (off : Nat) : RRes Kind :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .shared o
  | .ok 1 o => .ok (.unique false) o
  | .ok 2 o => .ok (.unique true) o
  | .ok 3 o => .ok .region o
  | .ok t _ => .err s!"fir: bad own kind {t}"

private def rFirCtorInfo (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes CtorInfo :=
  match rCtorKey b keyFuel off with
  | .err e => .err e | .ok key o1 => match rNat64 b o1 with
  | .err e => .err e | .ok tag o2 => match rNat64 b o2 with
  | .err e => .err e | .ok nobj o3 => match rNat64 b o3 with
  | .err e => .err e | .ok nscalar o4 => match rList rOwnKind b o4 with
  | .err e => .err e | .ok fieldKinds o5 =>
    .ok { key, tag, nobj, nscalar, fieldKinds } o5

private def rRep (b : ByteArray) (off : Nat) : RRes Rep :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .obj o | .ok 1 o => .ok .tobj o | .ok 2 o => .ok .word o | .ok 3 o => .ok .erased o
  | .ok t _ => .err s!"fir: bad rep {t}"

private def rFirArg (b : ByteArray) (off : Nat) : RRes Arg :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok x o1 => .ok (.var x) o1
  | .ok 1 o => match rLit b o with | .err e => .err e | .ok l o1 => .ok (.lit l) o1
  | .ok 2 o => .ok .erased o
  | .ok t _ => .err s!"fir: bad arg tag {t}"

private def rFirRhs (b : ByteArray) (keyFuel : Nat) (off : Nat) : RRes Rhs :=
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
  | .ok t _ => .err s!"fir: bad rhs tag {t}"

mutual

private def rCode (b : ByteArray) (keyFuel : Nat) : Nat → Nat → RRes Code
  | 0, _ => .err "fir: code fuel exhausted"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o =>
      match rNat64 b o with
      | .err e => .err e | .ok x o1 => match rFirRhs b keyFuel o1 with
      | .err e => .err e | .ok rhs o2 => match rCode b keyFuel fuel o2 with
      | .err e => .err e | .ok k o3 => .ok (.bind x rhs k) o3
    | .ok 1 o =>
      match rNat64 b o with
      | .err e => .err e | .ok j o1 => match rList rNat64 b o1 with
      | .err e => .err e | .ok ps o2 => match rBool b o2 with
      | .err e => .err e | .ok rec o3 => match rCode b keyFuel fuel o3 with
      | .err e => .err e | .ok body o4 => match rCode b keyFuel fuel o4 with
      | .err e => .err e | .ok k o5 => .ok (.jp j ps rec body k) o5
    | .ok 2 o =>
      match rNat64 b o with
      | .err e => .err e | .ok j o1 => match rList rFirArg b o1 with
      | .err e => .err e | .ok as o2 => .ok (.jmp j as) o2
    | .ok 3 o =>
      match rNat64 b o with
      | .err e => .err e | .ok x o1 => match rNat64 b o1 with
      | .err e => .err e | .ok na o2 => match rAltElems b keyFuel fuel na o2 [] with
      | .err e => .err e | .ok alts o3 => match rU8 b o3 with
      | .err e => .err e
      | .ok 0 o4 => .ok (.case x alts none) o4
      | .ok 1 o4 =>
        match rCode b keyFuel fuel o4 with | .err e => .err e | .ok dc o5 => .ok (.case x alts (some dc)) o5
      | .ok t _ => .err s!"fir: bad case dflt tag {t}"
    | .ok 4 o => match rFirArg b o with | .err e => .err e | .ok a o1 => .ok (.ret a) o1
    | .ok 5 o =>
      match rNat64 b o with
      | .err e => .err e | .ok f o1 => match rList rFirArg b o1 with
      | .err e => .err e | .ok as o2 => .ok (.tcall f as) o2
    | .ok 6 o => .ok .trap o
    | .ok t _ => .err s!"fir: bad code tag {t}"

private def rAltElems (b : ByteArray) (keyFuel : Nat) :
    Nat → Nat → Nat → List Alt → RRes (List Alt)
  | _, 0, off, acc => .ok acc.reverse off
  | 0, _ + 1, _, _ => .err "fir: alt list fuel exhausted"
  | fuel + 1, n + 1, off, acc =>
    match rCtorKey b keyFuel off with
    | .err e => .err e | .ok ck o1 => match rCode b keyFuel fuel o1 with
    | .err e => .err e | .ok body o2 => rAltElems b keyFuel fuel n o2 (.mk ck body :: acc)

end

private def rParam (b : ByteArray) (off : Nat) : RRes (Var × Rep) :=
  match rNat64 b off with
  | .err e => .err e | .ok v o1 => match rRep b o1 with
  | .err e => .err e | .ok r o2 => .ok (v, r) o2

private def rLetContract (b : ByteArray) (off : Nat) : RRes (Var × LetMode) :=
  match rNat64 b off with
  | .err e => .err e | .ok v o1 => match rLetMode b o1 with
  | .err e => .err e | .ok m o2 => .ok (v, m) o2

private def rFunPair (b : ByteArray) (keyFuel codeFuel : Nat) (off : Nat) : RRes (FunId × Fun) :=
  match rNat64 b off with
  | .err e => .err e | .ok f o1 => match rGKey b keyFuel o1 with
  | .err e => .err e | .ok key o2 => match rList rParam b o2 with
  | .err e => .err e | .ok params o3 => match rCode b keyFuel codeFuel o3 with
  | .err e => .err e | .ok body o4 => match rResultMode b o4 with
  | .err e => .err e | .ok result o5 => match rList rBinderMode b o5 with
  | .err e => .err e | .ok contracts o6 => match rList rLetContract b o6 with
  | .err e => .err e | .ok letContracts o7 => match rNat64 b o7 with
  | .err e => .err e | .ok vars o8 => match rNat64 b o8 with
  | .err e => .err e | .ok joins o9 =>
    .ok (f, { key, params, body, result, contracts, letContracts, vars, joins }) o9

private def rDiag (b : ByteArray) (off : Nat) : RRes (Option IxCC.Lam.Prim × String) :=
  match rOption rPrim b off with
  | .err e => .err e
  | .ok op? o1 => match rString b o1 with | .err e => .err e | .ok msg o2 => .ok (op?, msg) o2

def decodeFirOut (b : ByteArray) : Except String FirOut :=
  let keyFuel := 256
  let codeFuel := b.size + 64
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rBytes b o3 with
  | .err e => .error e | .ok rootAddr o4 => match rNat64 b o4 with
  | .err e => .error e | .ok reachedCount o5 => match rList rString b o5 with
  | .err e => .error e | .ok names o6 => match rNat64 b o6 with
  | .err e => .error e | .ok nUser o7 => match rList rPrim b o7 with
  | .err e => .error e | .ok natEntries o8 => match rList rDiag b o8 with
  | .err e => .error e | .ok natDiags o9 => match rList (rFunPair · keyFuel codeFuel ·) b o9 with
  | .err e => .error e | .ok fs o10 => match rNat64 b o10 with
  | .err e => .error e | .ok size o11 => match rList rNat64 b o11 with
  | .err e => .error e | .ok exports o12 => match rList (rLamCtorInfo · keyFuel ·) b o12 with
  | .err e => .error e | .ok ctors o13 => match rLamKnown b keyFuel o13 with
  | .err e => .error e | .ok known o14 =>
    if o14 != b.size then .error s!"fir: trailing bytes ({b.size - o14})"
    else
      let fir : IxCC.Fir.Program := { funs := IxCC.Src.NatMap.ofList fs, size, exports, ctors, known }
      .ok { cmd, flags, packTail, rootAddr, reachedCount, names, nUser, natEntries, natDiags, fir }

end IxCC.Bootstrap.SelfHost.FirCodec
