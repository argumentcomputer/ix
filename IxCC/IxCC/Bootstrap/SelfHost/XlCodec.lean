import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Xv.Syntax
import IxCC.Xv.XlSemantics
import IxCC.Xv.Stacking.Wrapper

/-!
# Clean First-Order `Xl` (`Xv.Program Loc`) Codec (`IxCC.Bootstrap.SelfHost.XlCodec`)

Lossless binary encoder/decoder for `XlOut` (`StageRegAlloc` → `StageEmit`):
- `cmd`, `flags`, `packTail`, `rootAddr`, `reachedCount`, `useCells`
- `xl : IxCC.Xv.LProgram` (ALL x86-64, BMI2, ADX, ABM/BMI1, SSE2/SSSE3/SSE4.2,
  AES-NI/PCLMULQDQ mnemonics, `vec16`, and register-resident `vec` XMM instructions)
- `envAllowRbp`, `envClobbers`, `reps`

Zero `NatLib`, zero `StateT`, zero `repr`, zero catch-all tags.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.XlCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Xv
open IxCC.X86 (GPR XMM Width Scale Condition Mnemonic OpEn Op Vec16Op VecBinOp VecShiftOp)
open IxCC.Xv.Stacking (ArgRep)

structure XlOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  useCells     : Bool
  xl           : LProgram
  envAllowRbp  : Bool
  envClobbers  : Array (List GPR)
  reps         : Array (Option (List ArgRep))
  deriving Inhabited

/-! ## Compact Enum Codecs (Exhaustive, Zero Catch-Alls) -/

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

private def xmmCode : XMM → UInt8
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

private def xmmOfCode : UInt8 → Option XMM
  | 0 => some .xmm0 | 1 => some .xmm1 | 2 => some .xmm2 | 3 => some .xmm3
  | 4 => some .xmm4 | 5 => some .xmm5 | 6 => some .xmm6 | 7 => some .xmm7
  | 8 => some .xmm8 | 9 => some .xmm9 | 10 => some .xmm10 | 11 => some .xmm11
  | 12 => some .xmm12 | 13 => some .xmm13 | 14 => some .xmm14 | 15 => some .xmm15
  | _ => none

private def widthCode : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def widthOfCode : UInt8 → Option Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def scaleCode : Scale → UInt8
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3

private def scaleOfCode : UInt8 → Option Scale
  | 0 => some .one | 1 => some .two | 2 => some .four | 3 => some .eight | _ => none

private def condCode : Condition → UInt8
  | .eq => 0 | .ne => 1 | .unsignedLt => 2 | .unsignedLe => 3
  | .unsignedGt => 4 | .unsignedGe => 5 | .signedLt => 6 | .signedLe => 7
  | .signedGt => 8 | .signedGe => 9

private def condOfCode : UInt8 → Option Condition
  | 0 => some .eq | 1 => some .ne | 2 => some .unsignedLt | 3 => some .unsignedLe
  | 4 => some .unsignedGt | 5 => some .unsignedGe | 6 => some .signedLt | 7 => some .signedLe
  | 8 => some .signedGt | 9 => some .signedGe | _ => none

private def opEnCode : OpEn → UInt8
  | .MR => 0 | .RM => 1 | .MI => 2 | .MI8 => 3 | .M => 4 | .MC => 5
  | .OI => 6 | .O => 7 | .RMI => 8 | .RMI8 => 9 | .RMV => 10 | .VRM => 11
  | .D32 => 12 | .ZO => 13

private def opEnOfCode : UInt8 → Option OpEn
  | 0 => some .MR | 1 => some .RM | 2 => some .MI | 3 => some .MI8
  | 4 => some .M | 5 => some .MC | 6 => some .OI | 7 => some .O
  | 8 => some .RMI | 9 => some .RMI8 | 10 => some .RMV | 11 => some .VRM
  | 12 => some .D32 | 13 => some .ZO | _ => none

private def vec16OpCode : Vec16Op → UInt8
  | .zero16 => 0 | .copy16 => 1 | .xor16 => 2 | .and16 => 3
  | .or16 => 4 | .add8x16 => 5 | .add32x4 => 6

private def vec16OpOfCode : UInt8 → Option Vec16Op
  | 0 => some .zero16 | 1 => some .copy16 | 2 => some .xor16 | 3 => some .and16
  | 4 => some .or16 | 5 => some .add8x16 | 6 => some .add32x4 | _ => none

private def vecBinOpCode : VecBinOp → UInt8
  | .pxor => 0 | .por => 1 | .pand => 2
  | .paddb => 3 | .paddd => 4 | .paddq => 5
  | .psubb => 6 | .psubd => 7
  | .punpckldq => 8 | .punpckhdq => 9
  | .pcmpeqb => 10 | .pcmpeqd => 11
  | .pshufb => 12

private def vecBinOpOfCode : UInt8 → Option VecBinOp
  | 0 => some .pxor | 1 => some .por | 2 => some .pand
  | 3 => some .paddb | 4 => some .paddd | 5 => some .paddq
  | 6 => some .psubb | 7 => some .psubd
  | 8 => some .punpckldq | 9 => some .punpckhdq
  | 10 => some .pcmpeqb | 11 => some .pcmpeqd
  | 12 => some .pshufb | _ => none

private def vecShiftOpCode : VecShiftOp → UInt8
  | .pslld => 0 | .psrld => 1

private def vecShiftOpOfCode : UInt8 → Option VecShiftOp
  | 0 => some .pslld | 1 => some .psrld | _ => none

private def resCode : IxCC.Sem.Resource → UInt8
  | .heap => 0 | .stack => 1 | .natOverflow => 2

private def resOfCode : UInt8 → Option IxCC.Sem.Resource
  | 0 => some .heap | 1 => some .stack | 2 => some .natOverflow | _ => none

private def argRepCode : ArgRep → UInt8
  | .nat => 0 | .word => 1

private def argRepOfCode : UInt8 → Option ArgRep
  | 0 => some .nat | 1 => some .word | _ => none

private def wMn (w : WBuf) : Mnemonic → WBuf
  | .add => w.push 0 | .adc => w.push 1 | .or => w.push 2 | .and => w.push 3
  | .sub => w.push 4 | .sbb => w.push 5 | .xor => w.push 6 | .cmp => w.push 7
  | .test => w.push 8 | .not => w.push 9 | .neg => w.push 10 | .dec => w.push 11
  | .shl => w.push 12 | .shr => w.push 13 | .sar => w.push 14 | .rol => w.push 15
  | .ror => w.push 16 | .bswap => w.push 17 | .bsr => w.push 18 | .lzcnt => w.push 19
  | .tzcnt => w.push 20 | .mov => w.push 21 | .movzx => w.push 22 | .movsx => w.push 23
  | .movsxd => w.push 24 | .lea => w.push 25 | .imul => w.push 26 | .mul => w.push 27
  | .div => w.push 28 | .idiv => w.push 29 | .cdq => w.push 30 | .cqo => w.push 31
  | .setcc c => (w.push 32).push (condCode c)
  | .cmovcc c => (w.push 33).push (condCode c)
  | .push => w.push 34 | .pop => w.push 35 | .call => w.push 36 | .jmp => w.push 37
  | .jcc c => (w.push 38).push (condCode c)
  | .ret => w.push 39
  | .movdqu => w.push 40 | .movdqa => w.push 41 | .pxor => w.push 42 | .por => w.push 43
  | .pand => w.push 44 | .paddb => w.push 45 | .paddd => w.push 46 | .paddq => w.push 47
  | .psubb => w.push 48 | .psubd => w.push 49 | .pslld => w.push 50 | .psrld => w.push 51
  | .punpckldq => w.push 52 | .punpckhdq => w.push 53 | .pshufd => w.push 54
  | .pcmpeqb => w.push 55 | .pcmpeqd => w.push 56 | .pmovmskb => w.push 57
  | .movd => w.push 58 | .movq => w.push 59 | .pshufb => w.push 60 | .popcnt => w.push 61
  | .aesenc => w.push 62 | .aesenclast => w.push 63 | .aesdec => w.push 64
  | .aesdeclast => w.push 65 | .aesimc => w.push 66 | .aeskeygenassist => w.push 67
  | .pclmulqdq => w.push 68
  | .rorx => w.push 69 | .shlx => w.push 70 | .shrx => w.push 71
  | .sarx => w.push 72 | .mulx => w.push 73
  | .adcx => w.push 74 | .adox => w.push 75

private def rMn0 (t : UInt8) : Option Mnemonic :=
  if t < 8 then
    if t < 4 then
      if t == 0 then some .add else if t == 1 then some .adc else if t == 2 then some .or else some .and
    else
      if t == 4 then some .sub else if t == 5 then some .sbb else if t == 6 then some .xor else some .cmp
  else
    if t < 12 then
      if t == 8 then some .test else if t == 9 then some .not else if t == 10 then some .neg else some .dec
    else
      if t == 12 then some .shl else if t == 13 then some .shr else if t == 14 then some .sar else some .rol

private def rMn1 (t : UInt8) : Option Mnemonic :=
  if t < 24 then
    if t < 20 then
      if t == 16 then some .ror else if t == 17 then some .bswap else if t == 18 then some .bsr else some .lzcnt
    else
      if t == 20 then some .tzcnt else if t == 21 then some .mov else if t == 22 then some .movzx else some .movsx
  else
    if t < 28 then
      if t == 24 then some .movsxd else if t == 25 then some .lea else if t == 26 then some .imul else some .mul
    else
      if t == 28 then some .div else if t == 29 then some .idiv else if t == 30 then some .cdq else some .cqo

private def rMn2 (t : UInt8) : Option Mnemonic :=
  if t < 40 then
    if t == 34 then some .push else if t == 35 then some .pop else if t == 36 then some .call
    else if t == 37 then some .jmp else if t == 39 then some .ret else none
  else
    if t < 44 then
      if t == 40 then some .movdqu else if t == 41 then some .movdqa else if t == 42 then some .pxor else some .por
    else
      if t == 44 then some .pand else if t == 45 then some .paddb else if t == 46 then some .paddd else some .paddq

private def rMn3 (t : UInt8) : Option Mnemonic :=
  if t < 56 then
    if t < 52 then
      if t == 48 then some .psubb else if t == 49 then some .psubd else if t == 50 then some .pslld else some .psrld
    else
      if t == 52 then some .punpckldq else if t == 53 then some .punpckhdq else if t == 54 then some .pshufd else some .pcmpeqb
  else
    if t < 60 then
      if t == 56 then some .pcmpeqd else if t == 57 then some .pmovmskb else if t == 58 then some .movd else some .movq
    else
      if t == 60 then some .pshufb else if t == 61 then some .popcnt else if t == 62 then some .aesenc else some .aesenclast

private def rMn4 (t : UInt8) : Option Mnemonic :=
  if t < 72 then
    if t < 68 then
      if t == 64 then some .aesdec else if t == 65 then some .aesdeclast else if t == 66 then some .aesimc else some .aeskeygenassist
    else
      if t == 68 then some .pclmulqdq else if t == 69 then some .rorx else if t == 70 then some .shlx else some .shrx
  else
    if t == 72 then some .sarx else if t == 73 then some .mulx else if t == 74 then some .adcx
    else if t == 75 then some .adox else none

private def rMn (b : ByteArray) (off : Nat) : RRes Mnemonic :=
  match rU8 b off with
  | .err e => .err e
  | .ok t o =>
    if t == 32 then
      match rU8 b o with
      | .err e => .err e
      | .ok cc o1 => match condOfCode cc with | some c => .ok (.setcc c) o1 | none => .err "xl: bad cond"
    else if t == 33 then
      match rU8 b o with
      | .err e => .err e
      | .ok cc o1 => match condOfCode cc with | some c => .ok (.cmovcc c) o1 | none => .err "xl: bad cond"
    else if t == 38 then
      match rU8 b o with
      | .err e => .err e
      | .ok cc o1 => match condOfCode cc with | some c => .ok (.jcc c) o1 | none => .err "xl: bad cond"
    else
      let mn? : Option Mnemonic :=
        if t < 32 then if t < 16 then rMn0 t else rMn1 t
        else if t < 64 then if t < 48 then rMn2 t else rMn3 t
        else rMn4 t
      match mn? with
      | some mn => .ok mn o
      | none => .err s!"xl: bad mnemonic tag {t}"

private def wOp (w : WBuf) (o : Op) : WBuf :=
  ((wMn w o.mn).push (widthCode o.w)).push (opEnCode o.form) |>.push (widthCode o.src)

private def rOp (b : ByteArray) (off : Nat) : RRes Op :=
  match rMn b off with
  | .err e => .err e
  | .ok mn o1 =>
    match rU8 b o1 with
    | .err e => .err e
    | .ok wc o2 =>
      match rU8 b o2 with
      | .err e => .err e
      | .ok fc o3 =>
        match rU8 b o3 with
        | .err e => .err e
        | .ok sc o4 =>
          match widthOfCode wc, opEnOfCode fc, widthOfCode sc with
          | some w, some form, some src => .ok { mn, w, form, src } o4
          | _, _, _ => .err "xl: bad op fields"

/-! ## `Loc`, `Amode`, `XArg`, `VecInst`, `Inst`, `Term`, `Func`, `LProgram` -/

private def rXMM (b : ByteArray) (off : Nat) : RRes XMM :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match xmmOfCode c with | some r => .ok r o | none => .err "xl: bad xmm"

private def wLoc (w : WBuf) : Loc → WBuf
  | .reg r => (w.push 0).push (gprCode r)
  | .slot i => wNat64 (w.push 1) i
  | .inArg i => wNat64 (w.push 2) i
  | .outArg i => wNat64 (w.push 3) i

private def rLoc (b : ByteArray) (off : Nat) : RRes Loc :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok rc o1 => match gprOfCode rc with | some r => .ok (.reg r) o1 | none => .err "xl: bad gpr"
  | .ok 1 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.slot i) o1
  | .ok 2 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.inArg i) o1
  | .ok 3 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.outArg i) o1
  | .ok t _ => .err s!"xl: bad loc tag {t}"

private def wBaseLoc (w : WBuf) : Base Loc → WBuf
  | .r x => wLoc (w.push 0) x
  | .ctx => w.push 1

private def rBaseLoc (b : ByteArray) (off : Nat) : RRes (Base Loc) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rLoc b o with | .err e => .err e | .ok l o1 => .ok (.r l) o1
  | .ok 1 o => .ok .ctx o
  | .ok t _ => .err s!"xl: bad base tag {t}"

private def wAmodeLoc (w : WBuf) (m : Amode Loc) : WBuf :=
  let w := wOption wBaseLoc w m.base
  let w := wOption (fun w (l, s) => (wLoc w l).push (scaleCode s)) w m.index
  wInt64 w m.disp.toInt

private def rIndexLoc (b : ByteArray) (off : Nat) : RRes (Loc × Scale) :=
  match rLoc b off with
  | .err e => .err e
  | .ok l o1 =>
    match rU8 b o1 with
    | .err e => .err e
    | .ok sc o2 => match scaleOfCode sc with | some s => .ok (l, s) o2 | none => .err "xl: bad scale"

private def rAmodeLoc (b : ByteArray) (off : Nat) : RRes (Amode Loc) :=
  match rOption rBaseLoc b off with
  | .err e => .err e
  | .ok base o1 =>
    match rOption rIndexLoc b o1 with
    | .err e => .err e
    | .ok index o2 =>
      match rInt64 b o2 with
      | .err e => .err e
      | .ok d o3 => .ok { base, index, disp := Int32.ofInt d } o3

private def wXArgLoc (w : WBuf) : XArg Loc → WBuf
  | .r x => wLoc (w.push 0) x
  | .m a => wAmodeLoc (w.push 1) a
  | .i k => wU64 (w.push 2) k

private def rXArgLoc (b : ByteArray) (off : Nat) : RRes (XArg Loc) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rLoc b o with | .err e => .err e | .ok l o1 => .ok (.r l) o1
  | .ok 1 o => match rAmodeLoc b o with | .err e => .err e | .ok m o1 => .ok (.m m) o1
  | .ok 2 o => match rU64 b o with | .err e => .err e | .ok k o1 => .ok (.i k) o1
  | .ok t _ => .err s!"xl: bad xarg tag {t}"

private def wChainPart (w : WBuf) (p : Op × List Loc × List (XArg Loc)) : WBuf :=
  wList wXArgLoc (wList wLoc (wOp w p.1) p.2.1) p.2.2

private def rChainPart (b : ByteArray) (off : Nat) : RRes (Op × List Loc × List (XArg Loc)) :=
  match rOp b off with
  | .err e => .err e
  | .ok op o1 =>
    match rList rLoc b o1 with
    | .err e => .err e
    | .ok defs o2 =>
      match rList rXArgLoc b o2 with
      | .err e => .err e
      | .ok args o3 => .ok (op, defs, args) o3

private def wVecInstLoc (w : WBuf) : VecInst Loc → WBuf
  | .vload128 dst src => wAmodeLoc ((w.push 0).push (xmmCode dst)) src
  | .vstore128 dst src => (wAmodeLoc (w.push 1) dst).push (xmmCode src)
  | .vmov dst src => ((w.push 2).push (xmmCode dst)).push (xmmCode src)
  | .vzero dst => (w.push 3).push (xmmCode dst)
  | .vbin op dst src => (((w.push 4).push (vecBinOpCode op)).push (xmmCode dst)).push (xmmCode src)
  | .vshift op dst imm => (((w.push 5).push (vecShiftOpCode op)).push (xmmCode dst)).push (imm &&& 0xFF)
  | .vpshufd dst src imm => (((w.push 6).push (xmmCode dst)).push (xmmCode src)).push (imm &&& 0xFF)
  | .vmovdFromGpr dst src => wLoc ((w.push 7).push (xmmCode dst)) src
  | .vmovdToGpr dst src => (wLoc (w.push 8) dst).push (xmmCode src)
  | .vmovqFromGpr dst src => wLoc ((w.push 9).push (xmmCode dst)) src
  | .vmovqToGpr dst src => (wLoc (w.push 10) dst).push (xmmCode src)
  | .vpmovmskb dst src => (wLoc (w.push 11) dst).push (xmmCode src)

private def rVecInstLoc (b : ByteArray) (off : Nat) : RRes (VecInst Loc) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rXMM b o with
    | .err e => .err e
    | .ok dst o1 => match rAmodeLoc b o1 with | .err e => .err e | .ok src o2 => .ok (.vload128 dst src) o2
  | .ok 1 o =>
    match rAmodeLoc b o with
    | .err e => .err e
    | .ok dst o1 => match rXMM b o1 with | .err e => .err e | .ok src o2 => .ok (.vstore128 dst src) o2
  | .ok 2 o =>
    match rXMM b o with
    | .err e => .err e
    | .ok dst o1 => match rXMM b o1 with | .err e => .err e | .ok src o2 => .ok (.vmov dst src) o2
  | .ok 3 o =>
    match rXMM b o with | .err e => .err e | .ok dst o1 => .ok (.vzero dst) o1
  | .ok 4 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok oc o1 =>
      match vecBinOpOfCode oc with
      | none => .err "xl: bad vecbinop"
      | some op =>
        match rXMM b o1 with
        | .err e => .err e
        | .ok dst o2 => match rXMM b o2 with | .err e => .err e | .ok src o3 => .ok (.vbin op dst src) o3
  | .ok 5 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok oc o1 =>
      match vecShiftOpOfCode oc with
      | none => .err "xl: bad vecshiftop"
      | some op =>
        match rXMM b o1 with
        | .err e => .err e
        | .ok dst o2 => match rU8 b o2 with | .err e => .err e | .ok imm o3 => .ok (.vshift op dst imm) o3
  | .ok 6 o =>
    match rXMM b o with
    | .err e => .err e
    | .ok dst o1 =>
      match rXMM b o1 with
      | .err e => .err e
      | .ok src o2 => match rU8 b o2 with | .err e => .err e | .ok imm o3 => .ok (.vpshufd dst src imm) o3
  | .ok 7 o =>
    match rXMM b o with
    | .err e => .err e
    | .ok dst o1 => match rLoc b o1 with | .err e => .err e | .ok src o2 => .ok (.vmovdFromGpr dst src) o2
  | .ok 8 o =>
    match rLoc b o with
    | .err e => .err e
    | .ok dst o1 => match rXMM b o1 with | .err e => .err e | .ok src o2 => .ok (.vmovdToGpr dst src) o2
  | .ok 9 o =>
    match rXMM b o with
    | .err e => .err e
    | .ok dst o1 => match rLoc b o1 with | .err e => .err e | .ok src o2 => .ok (.vmovqFromGpr dst src) o2
  | .ok 10 o =>
    match rLoc b o with
    | .err e => .err e
    | .ok dst o1 => match rXMM b o1 with | .err e => .err e | .ok src o2 => .ok (.vmovqToGpr dst src) o2
  | .ok 11 o =>
    match rLoc b o with
    | .err e => .err e
    | .ok dst o1 => match rXMM b o1 with | .err e => .err e | .ok src o2 => .ok (.vpmovmskb dst src) o2
  | .ok t _ => .err s!"xl: bad vecinst tag {t}"

private def wInstLoc (w : WBuf) : Inst Loc → WBuf
  | .op o defs args => wList wXArgLoc (wList wLoc (wOp (w.push 0) o) defs) args
  | .fused p pargs q defs cargs =>
    wList wXArgLoc (wList wLoc (wOp (wList wXArgLoc (wOp (w.push 1) p) pargs) q) defs) cargs
  | .chain parts => wList wChainPart (w.push 2) parts
  | .move d s => wLoc (wLoc (w.push 3) d) s
  | .zero x => wLoc (w.push 4) x
  | .call f args rets => wList wLoc (wList wLoc (wNat64 (w.push 5) f) args) rets
  | .vec16 op dst src1 src2 =>
    wOption wAmodeLoc (wOption wAmodeLoc (wAmodeLoc ((w.push 6).push (vec16OpCode op)) dst) src1) src2
  | .vec vi => wVecInstLoc (w.push 7) vi
  | .externCall id args rets => wList wLoc (wList wLoc (wNat64 (w.push 8) id) args) rets

private def rInstLoc (b : ByteArray) (off : Nat) : RRes (Inst Loc) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rOp b o with
    | .err e => .err e
    | .ok op o1 =>
      match rList rLoc b o1 with
      | .err e => .err e
      | .ok defs o2 =>
        match rList rXArgLoc b o2 with
        | .err e => .err e
        | .ok args o3 => .ok (.op op defs args) o3
  | .ok 1 o =>
    match rOp b o with
    | .err e => .err e
    | .ok p o1 =>
      match rList rXArgLoc b o1 with
      | .err e => .err e
      | .ok pargs o2 =>
        match rOp b o2 with
        | .err e => .err e
        | .ok q o3 =>
          match rList rLoc b o3 with
          | .err e => .err e
          | .ok defs o4 =>
            match rList rXArgLoc b o4 with
            | .err e => .err e
            | .ok cargs o5 => .ok (.fused p pargs q defs cargs) o5
  | .ok 2 o =>
    match rList rChainPart b o with
    | .err e => .err e
    | .ok parts o1 => .ok (.chain parts) o1
  | .ok 3 o =>
    match rLoc b o with
    | .err e => .err e
    | .ok d o1 =>
      match rLoc b o1 with
      | .err e => .err e
      | .ok s o2 => .ok (.move d s) o2
  | .ok 4 o => match rLoc b o with | .err e => .err e | .ok x o1 => .ok (.zero x) o1
  | .ok 5 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok f o1 =>
      match rList rLoc b o1 with
      | .err e => .err e
      | .ok args o2 =>
        match rList rLoc b o2 with
        | .err e => .err e
        | .ok rets o3 => .ok (.call f args rets) o3
  | .ok 6 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok oc o1 =>
      match vec16OpOfCode oc with
      | none => .err "xl: bad vec16op"
      | some op =>
        match rAmodeLoc b o1 with
        | .err e => .err e
        | .ok dst o2 =>
          match rOption rAmodeLoc b o2 with
          | .err e => .err e
          | .ok src1 o3 =>
            match rOption rAmodeLoc b o3 with
            | .err e => .err e
            | .ok src2 o4 => .ok (.vec16 op dst src1 src2) o4
  | .ok 7 o =>
    match rVecInstLoc b o with
    | .err e => .err e
    | .ok vi o1 => .ok (.vec vi) o1
  | .ok 8 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok id o1 =>
      match rList rLoc b o1 with
      | .err e => .err e
      | .ok args o2 =>
        match rList rLoc b o2 with
        | .err e => .err e
        | .ok rets o3 => .ok (.externCall id args rets) o3
  | .ok t _ => .err s!"xl: bad inst tag {t}"

private def wEdgeLoc (w : WBuf) (e : Edge Loc) : WBuf :=
  wList wLoc (wNat64 w e.target) e.args

private def rEdgeLoc (b : ByteArray) (off : Nat) : RRes (Edge Loc) :=
  match rNat64 b off with
  | .err e => .err e
  | .ok target o1 =>
    match rList rLoc b o1 with
    | .err e => .err e
    | .ok args o2 => .ok { target, args } o2

private def wTermLoc (w : WBuf) : Term Loc → WBuf
  | .jmp e => wEdgeLoc (w.push 0) e
  | .jcc p pargs defs c t f =>
    wEdgeLoc (wEdgeLoc ((wList wLoc (wList wXArgLoc (wOp (w.push 1) p) pargs) defs).push (condCode c)) t) f
  | .ret vs => wList wLoc (w.push 2) vs
  | .tail f args => wList wLoc (wNat64 (w.push 3) f) args
  | .fail r => (w.push 4).push (resCode r)
  | .trap => w.push 5

private def rTermLoc (b : ByteArray) (off : Nat) : RRes (Term Loc) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rEdgeLoc b o with | .err e => .err e | .ok e o1 => .ok (.jmp e) o1
  | .ok 1 o =>
    match rOp b o with
    | .err e => .err e
    | .ok p o1 =>
      match rList rXArgLoc b o1 with
      | .err e => .err e
      | .ok pargs o2 =>
        match rList rLoc b o2 with
        | .err e => .err e
        | .ok defs o3 =>
          match rU8 b o3 with
          | .err e => .err e
          | .ok cc o4 =>
            match condOfCode cc with
            | none => .err "xl: bad jcc cond"
            | some c =>
              match rEdgeLoc b o4 with
              | .err e => .err e
              | .ok t o5 =>
                match rEdgeLoc b o5 with
                | .err e => .err e
                | .ok f o6 => .ok (.jcc p pargs defs c t f) o6
  | .ok 2 o => match rList rLoc b o with | .err e => .err e | .ok vs o1 => .ok (.ret vs) o1
  | .ok 3 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok f o1 =>
      match rList rLoc b o1 with
      | .err e => .err e
      | .ok args o2 => .ok (.tail f args) o2
  | .ok 4 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok rc o1 => match resOfCode rc with | some r => .ok (.fail r) o1 | none => .err "xl: bad res"
  | .ok 5 o => .ok .trap o
  | .ok t _ => .err s!"xl: bad term tag {t}"

private def wBlockLoc (w : WBuf) (blk : Block Loc) : WBuf :=
  wBool (wTermLoc (wArray wInstLoc (wList wLoc w blk.params) blk.body) blk.term) blk.cold

private def rBlockLoc (b : ByteArray) (off : Nat) : RRes (Block Loc) :=
  match rList rLoc b off with
  | .err e => .err e
  | .ok params o1 =>
    match rArray rInstLoc b o1 with
    | .err e => .err e
    | .ok body o2 =>
      match rTermLoc b o2 with
      | .err e => .err e
      | .ok term o3 =>
        match rBool b o3 with
        | .err e => .err e
        | .ok cold o4 => .ok { params, body, term, cold } o4

private def wConv (w : WBuf) : IxCC.Lir.Conv → WBuf
  | .internal => w.push 0
  | .sysvExport sym => wString (w.push 1) sym

private def rConv (b : ByteArray) (off : Nat) : RRes IxCC.Lir.Conv :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .internal o
  | .ok 1 o => match rString b o with | .err e => .err e | .ok s o1 => .ok (.sysvExport s) o1
  | .ok t _ => .err s!"xl: bad conv tag {t}"

private def wFuncLoc (w : WBuf) (fn : Func Loc) : WBuf :=
  wConv (wArray wBlockLoc (wNat64 (wList wLoc (wString w fn.name) fn.params) fn.results) fn.blocks) fn.conv

private def rFuncLoc (b : ByteArray) (off : Nat) : RRes (Func Loc) :=
  match rString b off with
  | .err e => .err e
  | .ok name o1 =>
    match rList rLoc b o1 with
    | .err e => .err e
    | .ok params o2 =>
      match rNat64 b o2 with
      | .err e => .err e
      | .ok results o3 =>
        match rArray rBlockLoc b o3 with
        | .err e => .err e
        | .ok blocks o4 =>
          match rConv b o4 with
          | .err e => .err e
          | .ok conv o5 => .ok { name, params, results, blocks, conv } o5

private def rGPR (b : ByteArray) (off : Nat) : RRes GPR :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match gprOfCode c with | some r => .ok r o | none => .err "xl: bad gpr"

private def rArgRep (b : ByteArray) (off : Nat) : RRes ArgRep :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match argRepOfCode c with | some r => .ok r o | none => .err "xl: bad argrep"

def encodeXlOut (o : XlOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wBool w o.useCells
  let w := wArray wFuncLoc w o.xl.funcs
  let w := wNat64 w o.xl.main
  let w := wBool w o.envAllowRbp
  let w := wArray (wList fun w r => w.push (gprCode r)) w o.envClobbers
  wArray (wOption (wList fun w r => w.push (argRepCode r))) w o.reps

def decodeXlOut (b : ByteArray) : Except String XlOut :=
  match rU8 b 0 with
  | .err e => .error e
  | .ok cmd o1 =>
    match rU8 b o1 with
    | .err e => .error e
    | .ok flags o2 =>
      match rBytes b o2 with
      | .err e => .error e
      | .ok packTail o3 =>
        match rBytes b o3 with
        | .err e => .error e
        | .ok rootAddr o4 =>
          match rNat64 b o4 with
          | .err e => .error e
          | .ok reachedCount o5 =>
            match rBool b o5 with
            | .err e => .error e
            | .ok useCells o6 =>
              match rArray rFuncLoc b o6 with
              | .err e => .error e
              | .ok funcs o7 =>
                match rNat64 b o7 with
                | .err e => .error e
                | .ok main o8 =>
                  match rBool b o8 with
                  | .err e => .error e
                  | .ok envAllowRbp o9 =>
                    match rArray (rList rGPR) b o9 with
                    | .err e => .error e
                    | .ok envClobbers o10 =>
                      match rArray (rOption (rList rArgRep)) b o10 with
                      | .err e => .error e
                      | .ok reps o11 =>
                        if o11 != b.size then .error s!"xl: trailing bytes ({b.size - o11})"
                        else .ok { cmd, flags, packTail, rootAddr, reachedCount, useCells,
                                   xl := { funcs, main }, envAllowRbp, envClobbers, reps }

end IxCC.Bootstrap.SelfHost.XlCodec
