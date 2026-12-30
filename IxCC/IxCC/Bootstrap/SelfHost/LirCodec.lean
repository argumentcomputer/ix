import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Lir.Syntax
import IxCC.Xv.XlSemantics
import IxCC.Xv.Stacking.Wrapper

/-!
# Clean First-Order `Lir` + Lowering Metadata Codec (`IxCC.Bootstrap.SelfHost.LirCodec`)

Lossless binary encoder/decoder for `LowerOut` (Stage 2 → Stage 3 boundary):
- `cmd : UInt8`, `flags : UInt8`, `packTail : ByteArray`, `rootAddr : ByteArray` (32B),
  `reachedCount : Nat`, `useCells : Bool`
- `lir : IxCC.Lir.Program`
- `envAllowRbp : Bool`, `envClobbers : Array (List IxCC.X86.GPR)`
- `reps : Array (Option (List IxCC.Xv.Stacking.ArgRep))`

Zero `NatLib` (only `UInt64` and small `Nat < 2^62`), zero `StateT`, zero `repr`,
and zero imports of `Ixon`/`Src`/`Lam`/`Anf`/`Fir`/`Own`/`Cfg`/`Rt`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.LirCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Lir
open IxCC.X86 (GPR Scale)
open IxCC.Xv.Stacking (ArgRep)

structure LowerOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  useCells     : Bool
  lir          : IxCC.Lir.Program
  envAllowRbp  : Bool
  envClobbers  : Array (List GPR)
  reps         : Array (Option (List ArgRep))
  deriving Inhabited

/-! ## Enum Encoders / Decoders -/

private def gprCode : GPR → UInt8
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private def gprOfCode : UInt8 → Option GPR
  | 0 => some .rax | 1 => some .rcx | 2 => some .rdx | 3 => some .rbx
  | 4 => some .rsp | 5 => some .rbp | 6 => some .rsi | 7 => some .rdi
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _ => none

private def widthCode : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def widthOfCode : UInt8 → Option Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64
  | _ => none

private def scaleCode : Scale → UInt8
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3

private def scaleOfCode : UInt8 → Option Scale
  | 0 => some .one | 1 => some .two | 2 => some .four | 3 => some .eight
  | _ => none

private def extCode : Ext → UInt8
  | .zero => 0 | .sign => 1

private def extOfCode : UInt8 → Option Ext
  | 0 => some .zero | 1 => some .sign | _ => none

private def condCode : Cond → UInt8
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4 | .uge => 5
  | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9 | .tz => 10 | .tnz => 11

private def condOfCode : UInt8 → Option Cond
  | 0 => some .eq | 1 => some .ne | 2 => some .ult | 3 => some .ule
  | 4 => some .ugt | 5 => some .uge | 6 => some .slt | 7 => some .sle
  | 8 => some .sgt | 9 => some .sge | 10 => some .tz | 11 => some .tnz
  | _ => none

private def binOpCode : BinOp → UInt8
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .mul => 5
  | .shl => 6 | .shr => 7 | .sar => 8 | .rol => 9 | .ror => 10
  | .udiv => 11 | .urem => 12

private def binOpOfCode : UInt8 → Option BinOp
  | 0 => some .add | 1 => some .sub | 2 => some .and | 3 => some .or
  | 4 => some .xor | 5 => some .mul | 6 => some .shl | 7 => some .shr
  | 8 => some .sar | 9 => some .rol | 10 => some .ror | 11 => some .udiv
  | 12 => some .urem | _ => none

private def ovfCode : Ovf → UInt8
  | .addC => 0 | .subB => 1 | .mulOvf => 2

private def ovfOfCode : UInt8 → Option Ovf
  | 0 => some .addC | 1 => some .subB | 2 => some .mulOvf | _ => none

private def resCode : IxCC.Sem.Resource → UInt8
  | .heap => 0 | .stack => 1 | .natOverflow => 2

private def resOfCode : UInt8 → Option IxCC.Sem.Resource
  | 0 => some .heap | 1 => some .stack | 2 => some .natOverflow | _ => none

private def argRepCode : ArgRep → UInt8
  | .nat => 0 | .word => 1

private def argRepOfCode : UInt8 → Option ArgRep
  | 0 => some .nat | 1 => some .word | _ => none

/-! ## Encoders -/

private def wBase (w : WBuf) : Base → WBuf
  | .v x => wNat64 (w.push 0) x
  | .ctx => w.push 1

private def wDisp (w : WBuf) (i : Int) : WBuf :=
  let enc : Nat :=
    if i ≥ 0 then i.toNat * 2
    else (-i).toNat * 2 - 1
  wNat64 w enc

private def wAddr (w : WBuf) (m : Addr) : WBuf :=
  let w := wOption wBase w m.base
  let w := wOption (fun w (x, s) => (wNat64 w x).push (scaleCode s)) w m.index
  wDisp w m.disp

private def wArg (w : WBuf) : Arg → WBuf
  | .v x => wNat64 (w.push 0) x
  | .imm k => wU64 (w.push 1) k

private def wLimbOp (w : WBuf) : LimbOp → WBuf
  | .mulWide64 a b => wArg (wArg (w.push 0) a) b
  | .divWide64 hi lo d => wArg (wArg (wArg (w.push 1) hi) lo) d
  | .addCarry64 a b c => wArg (wArg (wArg (w.push 2) a) b) c
  | .subBorrow64 a b c => wArg (wArg (wArg (w.push 3) a) b) c
  | .mulAddCarry64 a b acc c => wArg (wArg (wArg (wArg (w.push 4) a) b) acc) c

private def wRhs (w : WBuf) : Rhs → WBuf
  | .arg a => wArg (w.push 0) a
  | .bin o wd a b => wArg (wArg ((w.push 1).push (binOpCode o) |>.push (widthCode wd)) a) b
  | .load wd e m => wAddr ((w.push 2).push (widthCode wd) |>.push (extCode e)) m
  | .addr m => wAddr (w.push 3) m
  | .select c wd a b t f =>
    wArg (wArg (wArg (wArg ((w.push 4).push (condCode c) |>.push (widthCode wd)) a) b) t) f
  | .test c wd a b => wArg (wArg ((w.push 5).push (condCode c) |>.push (widthCode wd)) a) b
  | .bsr64 a => wArg (w.push 6) a

private def wStmt (w : WBuf) : Stmt → WBuf
  | .assign x r => wRhs (wNat64 (w.push 0) x) r
  | .limb r1 r2 op => wLimbOp (wNat64 (wNat64 (w.push 1) r1) r2) op
  | .store wd m a => wArg (wAddr ((w.push 2).push (widthCode wd)) m) a
  | .call rs f as => wList wArg (wNat64 (wList wNat64 (w.push 3) rs) f) as

private def wEdge (w : WBuf) (e : Edge) : WBuf :=
  wList wArg (wNat64 w e.target) e.args

private def wTerm (w : WBuf) : Term → WBuf
  | .jump e => wEdge (w.push 0) e
  | .br c wd a b t f =>
    wEdge (wEdge (wArg (wArg ((w.push 1).push (condCode c) |>.push (widthCode wd)) a) b) t) f
  | .brOvf o x a b ok ovf =>
    wEdge (wEdge (wArg (wArg (wNat64 ((w.push 2).push (ovfCode o)) x) a) b) ok) ovf
  | .ret as => wList wArg (w.push 3) as
  | .tail f as => wList wArg (wNat64 (w.push 4) f) as
  | .fail r => (w.push 5).push (resCode r)
  | .trap => w.push 6

private def wBlock (w : WBuf) (blk : Block) : WBuf :=
  let w := wList wNat64 w blk.params
  let w := wArray wStmt w blk.body
  let w := wTerm w blk.term
  wBool w blk.cold

private def wConv (w : WBuf) : Conv → WBuf
  | .internal => w.push 0
  | .sysvExport sym => wString (w.push 1) sym

private def wFunc (w : WBuf) (fn : Func) : WBuf :=
  let w := wString w fn.name
  let w := wList wNat64 w fn.params
  let w := wNat64 w fn.results
  let w := wArray wBlock w fn.blocks
  wConv w fn.conv

def encodeLowerOut (o : LowerOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wBool w o.useCells
  let w := wArray wFunc w o.lir.funcs
  let w := wNat64 w o.lir.main
  let w := wBool w o.envAllowRbp
  let w := wArray (wList fun w r => w.push (gprCode r)) w o.envClobbers
  wArray (wOption (wList fun w r => w.push (argRepCode r))) w o.reps

/-! ## Decoders -/

private def rGPR (b : ByteArray) (off : Nat) : RRes GPR :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match gprOfCode c with
    | some r => .ok r off1
    | none => .err s!"lir: bad gpr code {c}"

private def rWidth (b : ByteArray) (off : Nat) : RRes Width :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match widthOfCode c with
    | some wd => .ok wd off1
    | none => .err s!"lir: bad width code {c}"

private def rScale (b : ByteArray) (off : Nat) : RRes Scale :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match scaleOfCode c with
    | some s => .ok s off1
    | none => .err s!"lir: bad scale code {c}"

private def rExt (b : ByteArray) (off : Nat) : RRes Ext :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match extOfCode c with
    | some e => .ok e off1
    | none => .err s!"lir: bad ext code {c}"

private def rCond (b : ByteArray) (off : Nat) : RRes Cond :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match condOfCode c with
    | some cd => .ok cd off1
    | none => .err s!"lir: bad cond code {c}"

private def rBinOp (b : ByteArray) (off : Nat) : RRes BinOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match binOpOfCode c with
    | some op => .ok op off1
    | none => .err s!"lir: bad binop code {c}"

private def rOvf (b : ByteArray) (off : Nat) : RRes Ovf :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match ovfOfCode c with
    | some o => .ok o off1
    | none => .err s!"lir: bad ovf code {c}"

private def rRes (b : ByteArray) (off : Nat) : RRes IxCC.Sem.Resource :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match resOfCode c with
    | some r => .ok r off1
    | none => .err s!"lir: bad resource code {c}"

private def rArgRep (b : ByteArray) (off : Nat) : RRes ArgRep :=
  match rU8 b off with
  | .err e => .err e
  | .ok c off1 =>
    match argRepOfCode c with
    | some r => .ok r off1
    | none => .err s!"lir: bad argrep code {c}"

private def rBase (b : ByteArray) (off : Nat) : RRes Base :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rNat64 b off1 with
    | .err e => .err e
    | .ok x off2 => .ok (.v x) off2
  | .ok 1 off1 => .ok .ctx off1
  | .ok t _ => .err s!"lir: bad base tag {t}"

private def rIndex (b : ByteArray) (off : Nat) : RRes (VReg × Scale) :=
  match rNat64 b off with
  | .err e => .err e
  | .ok x off1 =>
    match rScale b off1 with
    | .err e => .err e
    | .ok s off2 => .ok (x, s) off2

private def rAddr (b : ByteArray) (off : Nat) : RRes Addr :=
  match rOption rBase b off with
  | .err e => .err e
  | .ok base off1 =>
    match rOption rIndex b off1 with
    | .err e => .err e
    | .ok index off2 =>
      match rInt64 b off2 with
      | .err e => .err e
      | .ok disp off3 => .ok { base, index, disp } off3

private def rArg (b : ByteArray) (off : Nat) : RRes Arg :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rNat64 b off1 with
    | .err e => .err e
    | .ok x off2 => .ok (.v x) off2
  | .ok 1 off1 =>
    match rU64 b off1 with
    | .err e => .err e
    | .ok k off2 => .ok (.imm k) off2
  | .ok t _ => .err s!"lir: bad arg tag {t}"

private def rLimbOp (b : ByteArray) (off : Nat) : RRes LimbOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 =>
      match rArg b off2 with
      | .err e => .err e
      | .ok b' off3 => .ok (.mulWide64 a b') off3
  | .ok 1 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok hi off2 =>
      match rArg b off2 with
      | .err e => .err e
      | .ok lo off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok d off4 => .ok (.divWide64 hi lo d) off4
  | .ok 2 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 =>
      match rArg b off2 with
      | .err e => .err e
      | .ok b' off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok c off4 => .ok (.addCarry64 a b' c) off4
  | .ok 3 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 =>
      match rArg b off2 with
      | .err e => .err e
      | .ok b' off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok c off4 => .ok (.subBorrow64 a b' c) off4
  | .ok 4 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 =>
      match rArg b off2 with
      | .err e => .err e
      | .ok b' off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok acc off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok c off5 => .ok (.mulAddCarry64 a b' acc c) off5
  | .ok t _ => .err s!"lir: bad limbop tag {t}"

private def rRhs (b : ByteArray) (off : Nat) : RRes Rhs :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 => .ok (.arg a) off2
  | .ok 1 off1 =>
    match rBinOp b off1 with
    | .err e => .err e
    | .ok o off2 =>
      match rWidth b off2 with
      | .err e => .err e
      | .ok wd off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok b' off5 => .ok (.bin o wd a b') off5
  | .ok 2 off1 =>
    match rWidth b off1 with
    | .err e => .err e
    | .ok wd off2 =>
      match rExt b off2 with
      | .err e => .err e
      | .ok e off3 =>
        match rAddr b off3 with
        | .err e => .err e
        | .ok m off4 => .ok (.load wd e m) off4
  | .ok 3 off1 =>
    match rAddr b off1 with
    | .err e => .err e
    | .ok m off2 => .ok (.addr m) off2
  | .ok 4 off1 =>
    match rCond b off1 with
    | .err e => .err e
    | .ok c off2 =>
      match rWidth b off2 with
      | .err e => .err e
      | .ok wd off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok b' off5 =>
            match rArg b off5 with
            | .err e => .err e
            | .ok t off6 =>
              match rArg b off6 with
              | .err e => .err e
              | .ok f off7 => .ok (.select c wd a b' t f) off7
  | .ok 5 off1 =>
    match rCond b off1 with
    | .err e => .err e
    | .ok c off2 =>
      match rWidth b off2 with
      | .err e => .err e
      | .ok wd off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok b' off5 => .ok (.test c wd a b') off5
  | .ok 6 off1 =>
    match rArg b off1 with
    | .err e => .err e
    | .ok a off2 => .ok (.bsr64 a) off2
  | .ok t _ => .err s!"lir: bad rhs tag {t}"

private def rStmt (b : ByteArray) (off : Nat) : RRes Stmt :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rNat64 b off1 with
    | .err e => .err e
    | .ok x off2 =>
      match rRhs b off2 with
      | .err e => .err e
      | .ok r off3 => .ok (.assign x r) off3
  | .ok 1 off1 =>
    match rNat64 b off1 with
    | .err e => .err e
    | .ok r1 off2 =>
      match rNat64 b off2 with
      | .err e => .err e
      | .ok r2 off3 =>
        match rLimbOp b off3 with
        | .err e => .err e
        | .ok op off4 => .ok (.limb r1 r2 op) off4
  | .ok 2 off1 =>
    match rWidth b off1 with
    | .err e => .err e
    | .ok wd off2 =>
      match rAddr b off2 with
      | .err e => .err e
      | .ok m off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 => .ok (.store wd m a) off4
  | .ok 3 off1 =>
    match rList rNat64 b off1 with
    | .err e => .err e
    | .ok rs off2 =>
      match rNat64 b off2 with
      | .err e => .err e
      | .ok f off3 =>
        match rList rArg b off3 with
        | .err e => .err e
        | .ok as off4 => .ok (.call rs f as) off4
  | .ok t _ => .err s!"lir: bad stmt tag {t}"

private def rEdge (b : ByteArray) (off : Nat) : RRes Edge :=
  match rNat64 b off with
  | .err e => .err e
  | .ok target off1 =>
    match rList rArg b off1 with
    | .err e => .err e
    | .ok args off2 => .ok { target, args } off2

private def rTerm (b : ByteArray) (off : Nat) : RRes Term :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rEdge b off1 with
    | .err e => .err e
    | .ok e off2 => .ok (.jump e) off2
  | .ok 1 off1 =>
    match rCond b off1 with
    | .err e => .err e
    | .ok c off2 =>
      match rWidth b off2 with
      | .err e => .err e
      | .ok wd off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok b' off5 =>
            match rEdge b off5 with
            | .err e => .err e
            | .ok t off6 =>
              match rEdge b off6 with
              | .err e => .err e
              | .ok f off7 => .ok (.br c wd a b' t f) off7
  | .ok 2 off1 =>
    match rOvf b off1 with
    | .err e => .err e
    | .ok o off2 =>
      match rNat64 b off2 with
      | .err e => .err e
      | .ok x off3 =>
        match rArg b off3 with
        | .err e => .err e
        | .ok a off4 =>
          match rArg b off4 with
          | .err e => .err e
          | .ok b' off5 =>
            match rEdge b off5 with
            | .err e => .err e
            | .ok ok off6 =>
              match rEdge b off6 with
              | .err e => .err e
              | .ok ovf off7 => .ok (.brOvf o x a b' ok ovf) off7
  | .ok 3 off1 =>
    match rList rArg b off1 with
    | .err e => .err e
    | .ok as off2 => .ok (.ret as) off2
  | .ok 4 off1 =>
    match rNat64 b off1 with
    | .err e => .err e
    | .ok f off2 =>
      match rList rArg b off2 with
      | .err e => .err e
      | .ok as off3 => .ok (.tail f as) off3
  | .ok 5 off1 =>
    match rRes b off1 with
    | .err e => .err e
    | .ok r off2 => .ok (.fail r) off2
  | .ok 6 off1 => .ok .trap off1
  | .ok t _ => .err s!"lir: bad term tag {t}"

private def rBlock (b : ByteArray) (off : Nat) : RRes Block :=
  match rList rNat64 b off with
  | .err e => .err e
  | .ok params off1 =>
    match rArray rStmt b off1 with
    | .err e => .err e
    | .ok body off2 =>
      match rTerm b off2 with
      | .err e => .err e
      | .ok term off3 =>
        match rBool b off3 with
        | .err e => .err e
        | .ok cold off4 => .ok { params, body, term, cold } off4

private def rConv (b : ByteArray) (off : Nat) : RRes Conv :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 => .ok .internal off1
  | .ok 1 off1 =>
    match rString b off1 with
    | .err e => .err e
    | .ok sym off2 => .ok (.sysvExport sym) off2
  | .ok t _ => .err s!"lir: bad conv tag {t}"

private def rFunc (b : ByteArray) (off : Nat) : RRes Func :=
  match rString b off with
  | .err e => .err e
  | .ok name off1 =>
    match rList rNat64 b off1 with
    | .err e => .err e
    | .ok params off2 =>
      match rNat64 b off2 with
      | .err e => .err e
      | .ok results off3 =>
        match rArray rBlock b off3 with
        | .err e => .err e
        | .ok blocks off4 =>
          match rConv b off4 with
          | .err e => .err e
          | .ok conv off5 => .ok { name, params, results, blocks, conv } off5

def decodeLowerOut (b : ByteArray) : Except String LowerOut :=
  match rU8 b 0 with
  | .err e => .error e
  | .ok cmd off1 =>
    match rU8 b off1 with
    | .err e => .error e
    | .ok flags off2 =>
      match rBytes b off2 with
      | .err e => .error e
      | .ok packTail off3 =>
        match rBytes b off3 with
        | .err e => .error e
        | .ok rootAddr off4 =>
          match rNat64 b off4 with
          | .err e => .error e
          | .ok reachedCount off5 =>
            match rBool b off5 with
            | .err e => .error e
            | .ok useCells off6 =>
              match rArray rFunc b off6 with
              | .err e => .error e
              | .ok funcs off7 =>
                match rNat64 b off7 with
                | .err e => .error e
                | .ok main off8 =>
                  match rBool b off8 with
                  | .err e => .error e
                  | .ok envAllowRbp off9 =>
                    match rArray (rList rGPR) b off9 with
                    | .err e => .error e
                    | .ok envClobbers off10 =>
                      match rArray (rOption (rList rArgRep)) b off10 with
                      | .err e => .error e
                      | .ok reps off11 =>
                        if off11 != b.size then
                          .error s!"lir: trailing bytes ({b.size - off11})"
                        else
                          .ok { cmd, flags, packTail, rootAddr, reachedCount, useCells,
                                lir := { funcs, main }, envAllowRbp, envClobbers, reps }

end IxCC.Bootstrap.SelfHost.LirCodec
