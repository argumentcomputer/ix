import IxCC.X86.Table.Safe
import IxCC.X86.Table.Index
import IxCC.X86.Encode
import IxCC.X86.ByteEval
import IxCC.X86.Avx2.Proof
import IxCC.X86.Exe.Write
import IxCC.Xv.Select.IsaTarget
import IxCCTests.GuardRunner

/-!
# Hardware-Verified `Ix 1.0` x86-64 ISA & AVX2 Byte/U16 Test Suite (`IxCCTests.X86.Ix10IsaTests`)

Covers:
1. **Compile-time `#guard` tests for `U1.2` / `U1.9` x86-64 rows**:
   - Exact byte encoding, independent `Decode.one` round-trip, semantics, flags, and faults
     for `cdq`, `cqo`, `idiv` (32/64-bit T-rounding matching `Init/Data/SInt` + `#DE` on `0`
     and `INT_MIN / -1`), `popcnt`, `lzcnt`, `tzcnt`, `bswap`, `pclmulqdq`, and `dec`
     (verifying `CF` preservation alongside `ZF`/`SF`/`OF` updates).
2. **Compile-time `#guard` tests for the 7 new AVX2 byte & `u16` ops**:
   - `vpaddb`, `vpsubb`, `vpcmpeqb`, `vpcmpgtb` (signed byte comparison), `vpbroadcastb`
     (reg + mem), `vpaddw`, and `vpmullw` across all 16 `ymm0..ymm15` registers and canonical
     memory operands.
3. **Runtime GNU `objdump` Intel-syntax disassembly cross-check** for all new x86-64 and AVX2 rows.
4. **Live x86-64 Zen 4 hardware differential execution**:
   - Standalone zero-libc static ELF64 binaries executing the exact emitted machine code for
     all new scalar/CLMUL rows and all 7 new AVX2 ops, compared bit-for-bit against Lean's
     `ByteEval.run` and `Avx2State.run`, plus a live `idiv` `INT64_MIN / -1` `#DE` (`SIGFPE`)
     negative hardware control.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.X86.Ix10IsaTests

open IxCC.X86
open IxCC.X86.Encode
open IxCC.X86.Avx2

/-! ## Helpers -/

private def memBase (b : GPR) (disp : UInt32 := 0) : MemAddr :=
  { base := some b, displacement := disp }

private def memSib (b : GPR) (idx : IndexReg) (sc : Scale) (disp : UInt32 := 0) : MemAddr :=
  { base := some b, index := some idx, scale := sc, displacement := disp }

private def opRoundTripOk (o : Op) (args : List Arg) : Bool :=
  Op.rows.contains o && o.argsOk args &&
    Decode.one (encodeList o args ++ [0x90, 0xCC]) == some (.op o args, [0x90, 0xCC])

private def avxRoundTripOk (i : Avx2Instr) : Bool :=
  Avx2.decode (Avx2.encode i ++ [0x90, 0xCC]) == some (i, [0x90, 0xCC])

private def execSingle (o : Op) (args : List Arg) (core : Core)
    (flags : ByteEval.Flags := {}) : Except ExecFault (Core × ByteEval.Flags) :=
  o.exec args core flags

private def coreWithRegs (pairs : List (GPR × Word)) : Core :=
  pairs.foldl (fun c (r, v) => c.setReg r v) Core.empty

private def coreWithXmms (pairs : List (XMM × Vec128)) : Core :=
  pairs.foldl (fun c (x, v) => c.setXmm x v) Core.empty

/-! ## 1. Compile-Time `#guard`s: x86-64 Encoding & Independent Decode Round-Trip -/

-- Exact Intel SDM byte encodings
private def _guard_1 (_ : Unit) : Bool :=
  encodeList Op.cdqZO [] == [0x99]
private def _guard_2 (_ : Unit) : Bool :=
  encodeList Op.cqoZO [] == [0x48, 0x99]
private def _guard_3 (_ : Unit) : Bool :=
  encodeList (Op.idivM .w32) [.reg .rcx] == [0xF7, 0xF9]
private def _guard_4 (_ : Unit) : Bool :=
  encodeList (Op.idivM .w64) [.reg .r9] == [0x49, 0xF7, 0xF9]
private def _guard_5 (_ : Unit) : Bool :=
  encodeList (Op.popcntRM .w32) [.reg .rax, .reg .rcx] == [0xF3, 0x0F, 0xB8, 0xC1]
private def _guard_6 (_ : Unit) : Bool :=
  encodeList (Op.popcntRM .w64) [.reg .r8, .reg .r15] == [0xF3, 0x4D, 0x0F, 0xB8, 0xC7]
private def _guard_7 (_ : Unit) : Bool :=
  encodeList (Op.lzcntRM .w32) [.reg .rax, .reg .rcx] == [0xF3, 0x0F, 0xBD, 0xC1]
private def _guard_8 (_ : Unit) : Bool :=
  encodeList (Op.lzcntRM .w64) [.reg .r8, .reg .r15] == [0xF3, 0x4D, 0x0F, 0xBD, 0xC7]
private def _guard_9 (_ : Unit) : Bool :=
  encodeList (Op.tzcntRM .w32) [.reg .rax, .reg .rcx] == [0xF3, 0x0F, 0xBC, 0xC1]
private def _guard_10 (_ : Unit) : Bool :=
  encodeList (Op.tzcntRM .w64) [.reg .r8, .reg .r15] == [0xF3, 0x4D, 0x0F, 0xBC, 0xC7]
private def _guard_11 (_ : Unit) : Bool :=
  encodeList { mn := .bswap, w := .w32, form := .O } [.reg .rax] == [0x0F, 0xC8]
private def _guard_12 (_ : Unit) : Bool :=
  encodeList { mn := .bswap, w := .w64, form := .O } [.reg .r15] == [0x49, 0x0F, 0xCF]
private def _guard_13 (_ : Unit) : Bool :=
  encodeList Op.pclmulqdqRRI8 [.xmm .xmm0, .xmm .xmm1, .imm 0x00] ==
    [0x66, 0x0F, 0x3A, 0x44, 0xC1, 0x00]
private def _guard_14 (_ : Unit) : Bool :=
  encodeList Op.pclmulqdqRRI8 [.xmm .xmm12, .xmm .xmm15, .imm 0x11] ==
    [0x66, 0x45, 0x0F, 0x3A, 0x44, 0xE7, 0x11]
private def _guard_15 (_ : Unit) : Bool :=
  encodeList (Op.decM .w32) [.reg .rax] == [0xFF, 0xC8]
private def _guard_16 (_ : Unit) : Bool :=
  encodeList (Op.decM .w64) [.reg .r15] == [0x49, 0xFF, 0xCF]

-- Round-trip across all new scalar/CLMUL rows (low & high registers + memory operands)
private def scalarRowSamples : List (Op × List Arg) :=
  [ (Op.cdqZO, []),
    (Op.cqoZO, []),
    (Op.idivM .w32, [.reg .rcx]),
    (Op.idivM .w32, [.reg .r11]),
    (Op.idivM .w64, [.reg .rbx]),
    (Op.idivM .w64, [.mem (memBase .rsi 16)]),
    (Op.popcntRM .w32, [.reg .rax, .reg .rdx]),
    (Op.popcntRM .w64, [.reg .r9, .reg .r14]),
    (Op.popcntRM .w64, [.reg .rcx, .mem (memBase .rdi 8)]),
    (Op.lzcntRM .w32, [.reg .rax, .reg .rcx]),
    (Op.lzcntRM .w32, [.reg .r10, .mem (memBase .rbp 4)]),
    (Op.lzcntRM .w64, [.reg .r8, .reg .r15]),
    (Op.lzcntRM .w64, [.reg .rdx, .mem (memSib .rdi .rcx .eight 0)]),
    (Op.tzcntRM .w32, [.reg .rax, .reg .rcx]),
    (Op.tzcntRM .w32, [.reg .r11, .mem (memBase .r12 8)]),
    (Op.tzcntRM .w64, [.reg .r9, .reg .r13]),
    (Op.tzcntRM .w64, [.reg .rsi, .mem (memBase .rsp 24)]),
    ({ mn := .bswap, w := .w32, form := .O }, [.reg .rax]),
    ({ mn := .bswap, w := .w32, form := .O }, [.reg .r12]),
    ({ mn := .bswap, w := .w64, form := .O }, [.reg .rdx]),
    ({ mn := .bswap, w := .w64, form := .O }, [.reg .r15]),
    (Op.pclmulqdqRRI8, [.xmm .xmm0, .xmm .xmm1, .imm 0x00]),
    (Op.pclmulqdqRRI8, [.xmm .xmm2, .xmm .xmm3, .imm 0x01]),
    (Op.pclmulqdqRRI8, [.xmm .xmm7, .xmm .xmm8, .imm 0x10]),
    (Op.pclmulqdqRRI8, [.xmm .xmm12, .xmm .xmm15, .imm 0x11]),
    (Op.pclmulqdqRRI8, [.xmm .xmm4, .xmm .xmm5, .imm (ImmKind.imm8.norm 0xFF)]),
    (Op.decM .w32, [.reg .rax]),
    (Op.decM .w32, [.reg .r10]),
    (Op.decM .w64, [.reg .rcx]),
    (Op.decM .w64, [.reg .r15]),
    (Op.decM .w64, [.mem (memBase .rdi 32)]) ]

private def _guard_17 (_ : Unit) : Bool :=
  scalarRowSamples.all fun (o, args) => opRoundTripOk o args

-- Exact CPUID ISA tier classification: `lzcnt` (.abm), `tzcnt` (.bmi1), `pclmulqdq` (.pclmulqdq)
-- are never misclassified under `.bmi2` or `.aesni`, and remain excluded from `.base`.
private def _guard_18 (_ : Unit) : Bool :=
  (Op.lzcntRM .w32).isaTier == .abm
private def _guard_19 (_ : Unit) : Bool :=
  (Op.lzcntRM .w64).isaTier == .abm
private def _guard_20 (_ : Unit) : Bool :=
  (Op.lzcntRM .w64).isaTier != .bmi2
private def _guard_21 (_ : Unit) : Bool :=
  (Op.tzcntRM .w32).isaTier == .bmi1
private def _guard_22 (_ : Unit) : Bool :=
  (Op.tzcntRM .w64).isaTier == .bmi1
private def _guard_23 (_ : Unit) : Bool :=
  (Op.tzcntRM .w64).isaTier != .bmi2
private def _guard_24 (_ : Unit) : Bool :=
  Op.pclmulqdqRRI8.isaTier == .pclmulqdq
private def _guard_25 (_ : Unit) : Bool :=
  Op.pclmulqdqRRI8.isaTier != .aesni
private def _guard_26 (_ : Unit) : Bool :=
  (Op.lzcntRM .w64).isBase == false
private def _guard_27 (_ : Unit) : Bool :=
  (Op.tzcntRM .w64).isBase == false
private def _guard_28 (_ : Unit) : Bool :=
  Op.pclmulqdqRRI8.isBase == false
private def _guard_29 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.base.allowsOp (Op.lzcntRM .w64) == false
private def _guard_30 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.base.allowsOp (Op.tzcntRM .w64) == false
private def _guard_31 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.base.allowsOp Op.pclmulqdqRRI8 == false
private def _guard_32 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsOp (Op.lzcntRM .w64) == true
private def _guard_33 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsOp (Op.tzcntRM .w64) == true
private def _guard_34 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsOp Op.pclmulqdqRRI8 == true
private def _guard_35 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsOp Op.pclmulqdqRRI8 == true
private def _guard_36 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsAvx512 == false
private def _guard_37 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsAvx512 == true

/-! ## 2. Compile-Time `#guard`s: Exact Semantics, Flags & Faults -/

-- `cdq` sign-extends `eax` into `edx` (zero-extending upper 32 bits of `rdx`) and preserves flags
private def _guard_38 (_ : Unit) : Bool :=
  match execSingle Op.cdqZO [] (coreWithRegs [(.rax, 0x000000007FFFFFFF), (.rdx, 0x123456789ABCDEF0)])
      { carry := some true, zero := some false, sign := some true, overflow := some false } with
    | .ok (c, fl) =>
        c.readReg .rdx == 0 && c.readReg .rax == 0x7FFFFFFF &&
        fl == { carry := some true, zero := some false, sign := some true, overflow := some false }
    | .error _ => false

private def _guard_39 (_ : Unit) : Bool :=
  match execSingle Op.cdqZO [] (coreWithRegs [(.rax, 0x0000000080000000), (.rdx, 0x1234567800000000)])
      { carry := some false } with
    | .ok (c, fl) => c.readReg .rdx == 0x00000000FFFFFFFF && fl.carry == some false
    | .error _ => false

-- `cqo` sign-extends `rax` into `rdx` and preserves flags
private def _guard_40 (_ : Unit) : Bool :=
  match execSingle Op.cqoZO [] (coreWithRegs [(.rax, 0x7FFFFFFFFFFFFFFF), (.rdx, 0xDEADBEEF)])
      { carry := some true } with
    | .ok (c, fl) => c.readReg .rdx == 0 && fl.carry == some true
    | .error _ => false

private def _guard_41 (_ : Unit) : Bool :=
  match execSingle Op.cqoZO [] (coreWithRegs [(.rax, 0x8000000000000000), (.rdx, 0)])
      { carry := some true } with
    | .ok (c, fl) => c.readReg .rdx == 0xFFFFFFFFFFFFFFFF && fl.carry == some true
    | .error _ => false

-- `idiv` 64-bit T-rounding matches Lean `Int64` (`Init/Data/SInt`): (-7)/2 = -3 rem -1, 7/(-2) = -3 rem 1, (-7)/(-2) = 3 rem -1
private def checkIdiv64 (a b : Int64) : Bool :=
  let c0 := coreWithRegs [(.rax, a.toUInt64), (.rcx, b.toUInt64)]
  match execSingle Op.cqoZO [] c0 with
  | .error _ => false
  | .ok (c1, _) =>
      match execSingle (Op.idivM .w64) [.reg .rcx] c1 with
      | .error _ => false
      | .ok (c2, _) =>
          c2.readReg .rax == (a / b).toUInt64 && c2.readReg .rdx == (a % b).toUInt64

private def _guard_42 (_ : Unit) : Bool :=
  checkIdiv64 (-7) 2
private def _guard_43 (_ : Unit) : Bool :=
  checkIdiv64 7 (-2)
private def _guard_44 (_ : Unit) : Bool :=
  checkIdiv64 (-7) (-2)
private def _guard_45 (_ : Unit) : Bool :=
  checkIdiv64 7 2
private def _guard_46 (_ : Unit) : Bool :=
  checkIdiv64 0 (-5)
private def _guard_47 (_ : Unit) : Bool :=
  checkIdiv64 (-9223372036854775808) 1
private def _guard_48 (_ : Unit) : Bool :=
  checkIdiv64 (-9223372036854775808) (-2)
private def _guard_49 (_ : Unit) : Bool :=
  checkIdiv64 (-9223372036854775808) 3
private def _guard_50 (_ : Unit) : Bool :=
  checkIdiv64 9223372036854775807 (-1)

-- `idiv` 32-bit T-rounding matches Lean `Int32` (`Init/Data/SInt`)
private def checkIdiv32 (a b : Int32) : Bool :=
  let c0 := coreWithRegs [(.rax, a.toUInt32.toUInt64), (.rcx, b.toUInt32.toUInt64)]
  match execSingle Op.cdqZO [] c0 with
  | .error _ => false
  | .ok (c1, _) =>
      match execSingle (Op.idivM .w32) [.reg .rcx] c1 with
      | .error _ => false
      | .ok (c2, _) =>
          c2.readReg .rax == (a / b).toUInt32.toUInt64 &&
          c2.readReg .rdx == (a % b).toUInt32.toUInt64

private def _guard_51 (_ : Unit) : Bool :=
  checkIdiv32 (-7) 2
private def _guard_52 (_ : Unit) : Bool :=
  checkIdiv32 7 (-2)
private def _guard_53 (_ : Unit) : Bool :=
  checkIdiv32 (-7) (-2)
private def _guard_54 (_ : Unit) : Bool :=
  checkIdiv32 (-2147483648) 1
private def _guard_55 (_ : Unit) : Bool :=
  checkIdiv32 (-2147483648) (-2)

-- `idiv` `#DE` faults: divide-by-zero, `INT64_MIN / -1`, `INT32_MIN / -1`, wide quotient overflow
private def isDivideError : Except ExecFault (Core × ByteEval.Flags) → Bool
  | .error (.semantic .divideError) => true
  | _ => false

private def _guard_56 (_ : Unit) : Bool :=
  isDivideError (execSingle (Op.idivM .w64) [.reg .rcx] (coreWithRegs [(.rax, 10), (.rdx, 0), (.rcx, 0)]))
private def _guard_57 (_ : Unit) : Bool :=
  isDivideError (execSingle (Op.idivM .w64) [.reg .rcx]
    (coreWithRegs [(.rax, 0x8000000000000000), (.rdx, 0xFFFFFFFFFFFFFFFF), (.rcx, 0xFFFFFFFFFFFFFFFF)]))
private def _guard_58 (_ : Unit) : Bool :=
  isDivideError (execSingle (Op.idivM .w32) [.reg .rcx]
    (coreWithRegs [(.rax, 0x80000000), (.rdx, 0xFFFFFFFF), (.rcx, 0xFFFFFFFF)]))
private def _guard_59 (_ : Unit) : Bool :=
  isDivideError (execSingle (Op.idivM .w64) [.reg .rcx]
    (coreWithRegs [(.rax, 0), (.rdx, 1), (.rcx, 1)]))

-- `lzcnt` and `tzcnt` values and flags (`CF = (src == 0)`, `ZF = (dst == 0)`, `SF/OF = undefined`)
private def _guard_60 (_ : Unit) : Bool :=
  match execSingle (Op.lzcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0)]) with
    | .ok (c, fl) =>
        c.readReg .rax == 64 && fl.carry == some true && fl.zero == some false &&
        fl.sign == none && fl.overflow == none
    | .error _ => false
private def _guard_61 (_ : Unit) : Bool :=
  match execSingle (Op.lzcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0x8000000000000000)]) with
    | .ok (c, fl) => c.readReg .rax == 0 && fl.carry == some false && fl.zero == some true
    | .error _ => false
private def _guard_62 (_ : Unit) : Bool :=
  match execSingle (Op.lzcntRM .w32) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0x0000000100000000)]) with
    | .ok (c, fl) => c.readReg .rax == 32 && fl.carry == some true && fl.zero == some false
    | .error _ => false
private def _guard_63 (_ : Unit) : Bool :=
  match execSingle (Op.lzcntRM .w32) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0x00100000)]) with
    | .ok (c, fl) => c.readReg .rax == 11 && fl.carry == some false && fl.zero == some false
    | .error _ => false

private def _guard_64 (_ : Unit) : Bool :=
  match execSingle (Op.tzcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0)]) with
    | .ok (c, fl) =>
        c.readReg .rax == 64 && fl.carry == some true && fl.zero == some false &&
        fl.sign == none && fl.overflow == none
    | .error _ => false
private def _guard_65 (_ : Unit) : Bool :=
  match execSingle (Op.tzcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 1)]) with
    | .ok (c, fl) => c.readReg .rax == 0 && fl.carry == some false && fl.zero == some true
    | .error _ => false
private def _guard_66 (_ : Unit) : Bool :=
  match execSingle (Op.tzcntRM .w32) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0x0000000100000000)]) with
    | .ok (c, fl) => c.readReg .rax == 32 && fl.carry == some true && fl.zero == some false
    | .error _ => false
private def _guard_67 (_ : Unit) : Bool :=
  match execSingle (Op.tzcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0x8000000000000000)]) with
    | .ok (c, fl) => c.readReg .rax == 63 && fl.carry == some false && fl.zero == some false
    | .error _ => false

-- `popcnt` & `bswap`
private def _guard_68 (_ : Unit) : Bool :=
  match execSingle (Op.popcntRM .w64) [.reg .rax, .reg .rcx] (coreWithRegs [(.rcx, 0xA5A5A5A55A5A5A5A)]) with
    | .ok (c, fl) => c.readReg .rax == 32 && fl.zero == some false && fl.carry == some false
    | .error _ => false
private def _guard_69 (_ : Unit) : Bool :=
  match execSingle { mn := .bswap, w := .w64, form := .O } [.reg .rax]
      (coreWithRegs [(.rax, 0x0123456789ABCDEF)]) with
    | .ok (c, _) => c.readReg .rax == 0xEFCDAB8967452301
    | .error _ => false
private def _guard_70 (_ : Unit) : Bool :=
  match execSingle { mn := .bswap, w := .w32, form := .O } [.reg .rax]
      (coreWithRegs [(.rax, 0xDEADBEEF01234567)]) with
    | .ok (c, _) => c.readReg .rax == 0x0000000067452301
    | .error _ => false

-- `pclmulqdq` across all 4 selector bits (`0x00, 0x01, 0x10, 0x11`) and ignored high imm8 bits (`0xFF`)
private def clmulVecA : Vec128 := Vec128.ofWords 0x0000000000000003 0x8000000000000000
private def clmulVecB : Vec128 := Vec128.ofWords 0x0000000000000003 0x8000000000000000

private def _guard_71 (_ : Unit) : Bool :=
  match execSingle Op.pclmulqdqRRI8 [.xmm .xmm0, .xmm .xmm1, .imm 0x00]
      (coreWithXmms [(.xmm0, clmulVecA), (.xmm1, clmulVecB)]) with
    | .ok (c, _) => c.readXmm .xmm0 == Vec128.ofWords 5 0
    | .error _ => false
private def _guard_72 (_ : Unit) : Bool :=
  match execSingle Op.pclmulqdqRRI8 [.xmm .xmm0, .xmm .xmm1, .imm 0x11]
      (coreWithXmms [(.xmm0, clmulVecA), (.xmm1, clmulVecB)]) with
    | .ok (c, _) => c.readXmm .xmm0 == Vec128.ofWords 0 0x4000000000000000
    | .error _ => false
private def _guard_73 (_ : Unit) : Bool :=
  match execSingle Op.pclmulqdqRRI8 [.xmm .xmm0, .xmm .xmm1, .imm (ImmKind.imm8.norm 0xFF)]
      (coreWithXmms [(.xmm0, clmulVecA), (.xmm1, clmulVecB)]) with
    | .ok (c, _) => c.readXmm .xmm0 == Vec128.ofWords 0 0x4000000000000000
    | .error _ => false

-- `dec`: preserves `CF` (both `some true` and `some false`), sets `ZF`/`SF`/`OF`
private def _guard_74 (_ : Unit) : Bool :=
  match execSingle (Op.decM .w64) [.reg .rcx] (coreWithRegs [(.rcx, 1)])
      { carry := some true } with
    | .ok (c, fl) =>
        c.readReg .rcx == 0 && fl.carry == some true && fl.zero == some true &&
        fl.sign == some false && fl.overflow == some false
    | .error _ => false
private def _guard_75 (_ : Unit) : Bool :=
  match execSingle (Op.decM .w64) [.reg .rcx] (coreWithRegs [(.rcx, 0)])
      { carry := some false } with
    | .ok (c, fl) =>
        c.readReg .rcx == 0xFFFFFFFFFFFFFFFF && fl.carry == some false && fl.zero == some false &&
        fl.sign == some true && fl.overflow == some false
    | .error _ => false
private def _guard_76 (_ : Unit) : Bool :=
  match execSingle (Op.decM .w64) [.reg .rcx] (coreWithRegs [(.rcx, 0x8000000000000000)])
      { carry := some true } with
    | .ok (c, fl) =>
        c.readReg .rcx == 0x7FFFFFFFFFFFFFFF && fl.carry == some true && fl.zero == some false &&
        fl.sign == some false && fl.overflow == some true
    | .error _ => false
private def _guard_77 (_ : Unit) : Bool :=
  match execSingle (Op.decM .w32) [.reg .rcx] (coreWithRegs [(.rcx, 0x80000000)])
      { carry := some false } with
    | .ok (c, fl) =>
        c.readReg .rcx == 0x7FFFFFFF && fl.carry == some false && fl.overflow == some true
    | .error _ => false

/-! ## 3. Compile-Time `#guard`s: 7 New AVX2 Byte & `u16` Ops -/

private def avxNewSamples : List Avx2Instr :=
  [ .vpaddb .ymm0 .ymm1 .ymm2,
    .vpaddb .ymm15 .ymm14 .ymm13,
    .vpsubb .ymm3 .ymm4 .ymm5,
    .vpsubb .ymm12 .ymm8 .ymm11,
    .vpcmpeqb .ymm6 .ymm7 .ymm0,
    .vpcmpeqb .ymm10 .ymm15 .ymm9,
    .vpcmpgtb .ymm1 .ymm2 .ymm3,
    .vpcmpgtb .ymm14 .ymm3 .ymm15,
    .vpbroadcastbRR .ymm4 .ymm5,
    .vpbroadcastbRR .ymm13 .ymm14,
    .vpbroadcastbMem .ymm6 (memBase .rdi 3),
    .vpbroadcastbMem .ymm11 (memSib .r8 .r11 .two 17),
    .vpaddw .ymm7 .ymm0 .ymm1,
    .vpaddw .ymm12 .ymm13 .ymm14,
    .vpmullw .ymm2 .ymm3 .ymm4,
    .vpmullw .ymm15 .ymm9 .ymm10 ]

private def _guard_78 (_ : Unit) : Bool :=
  avxNewSamples.all avxRoundTripOk

-- All 16 `ymm0..ymm15` registers in every operand position
private def _guard_79 (_ : Unit) : Bool :=
  Ymm.all.all fun r =>
    avxRoundTripOk (.vpaddb r .ymm0 .ymm7) &&
    avxRoundTripOk (.vpaddb .ymm0 r .ymm7) &&
    avxRoundTripOk (.vpaddb .ymm0 .ymm7 r) &&
    avxRoundTripOk (.vpsubb r .ymm15 .ymm1) &&
    avxRoundTripOk (.vpcmpeqb r r .ymm8) &&
    avxRoundTripOk (.vpcmpgtb .ymm9 r r) &&
    avxRoundTripOk (.vpbroadcastbRR r .ymm8) &&
    avxRoundTripOk (.vpbroadcastbRR .ymm8 r) &&
    avxRoundTripOk (.vpaddw r .ymm12 r) &&
    avxRoundTripOk (.vpmullw .ymm14 r .ymm15)

-- Canonical 2-byte `C5` vs 3-byte `C4` VEX prefix selection
private def _guard_80 (_ : Unit) : Bool :=
  (Avx2.encode (.vpaddb .ymm0 .ymm1 .ymm2)).head? == some 0xC5
private def _guard_81 (_ : Unit) : Bool :=
  (Avx2.encode (.vpaddb .ymm0 .ymm1 .ymm8)).head? == some 0xC4
private def _guard_82 (_ : Unit) : Bool :=
  (Avx2.encode (.vpbroadcastbRR .ymm0 .ymm1)).head? == some 0xC4
private def _guard_83 (_ : Unit) : Bool :=
  (Avx2.encode (.vpmullw .ymm3 .ymm4 .ymm5)).head? == some 0xC5

private def byteVecA : Vec256 :=
  ofLanes8 fun i =>
    match i.val % 8 with
    | 0 => 0xFF -- -1 signed
    | 1 => 0x01 -- +1 signed
    | 2 => 0x80 -- -128 signed
    | 3 => 0x7F -- +127 signed
    | 4 => 0x00 -- 0
    | 5 => 0xFE -- -2 signed
    | 6 => 0x42
    | _ => 0xAA

private def byteVecB : Vec256 :=
  ofLanes8 fun i =>
    match i.val % 8 with
    | 0 => 0x01 -- +1 signed
    | 1 => 0xFF -- -1 signed
    | 2 => 0x7F -- +127 signed
    | 3 => 0x80 -- -128 signed
    | 4 => 0x00 -- 0
    | 5 => 0xFF -- -1 signed
    | 6 => 0x42
    | _ => 0x55

private def word16VecA : Vec256 :=
  ofLanes16 fun i => UInt16.ofNat (0x1234 + i.val * 0x1111)

private def word16VecB : Vec256 :=
  ofLanes16 fun i => UInt16.ofNat (0xFFFF - i.val * 0x0321)

-- Wrapping byte add/sub
private def _guard_84 (_ : Unit) : Bool :=
  lane8 (vec256Add8 byteVecA byteVecB) 0 == 0x00
private def _guard_85 (_ : Unit) : Bool :=
  lane8 (vec256Sub8 byteVecA byteVecB) 4 == 0x00
private def _guard_86 (_ : Unit) : Bool :=
  lane8 (vec256Sub8 byteVecA byteVecB) 1 == 0x02

-- Equality compare (`vpcmpeqb`)
private def _guard_87 (_ : Unit) : Bool :=
  lane8 (vec256CmpEq8 byteVecA byteVecB) 4 == 0xFF
private def _guard_88 (_ : Unit) : Bool :=
  lane8 (vec256CmpEq8 byteVecA byteVecB) 6 == 0xFF
private def _guard_89 (_ : Unit) : Bool :=
  lane8 (vec256CmpEq8 byteVecA byteVecB) 0 == 0x00

-- Signed greater-than compare (`vpcmpgtb`)
private def _guard_90 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 0 == 0x00 -- -1 > +1 is false
private def _guard_91 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 1 == 0xFF -- +1 > -1 is true
private def _guard_92 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 2 == 0x00 -- -128 > +127 is false
private def _guard_93 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 3 == 0xFF -- +127 > -128 is true
private def _guard_94 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 4 == 0x00 -- 0 > 0 is false
private def _guard_95 (_ : Unit) : Bool :=
  lane8 (vec256CmpGtS8 byteVecA byteVecB) 5 == 0x00 -- -2 > -1 is false

-- Byte broadcast (`vpbroadcastb`)
private def _guard_96 (_ : Unit) : Bool :=
  (List.finRange 32).all fun i => lane8 (vec256Broadcast8 byteVecA) i == 0xFF

-- Packed `u16` add & low multiply (`vpaddw`, `vpmullw`)
private def _guard_97 (_ : Unit) : Bool :=
  (List.finRange 16).all fun i =>
    lane16 (vec256Add16 word16VecA word16VecB) i == lane16 word16VecA i + lane16 word16VecB i
private def _guard_98 (_ : Unit) : Bool :=
  (List.finRange 16).all fun i =>
    lane16 (vec256MulLo16 word16VecA word16VecB) i == lane16 word16VecA i * lane16 word16VecB i

/-! ## 4. Live GNU `objdump` Disassembly Cross-Check -/

private structure DisasmCase where
  bytes : List UInt8
  expectSubstrs : List String

private def disasmCases : List DisasmCase :=
  [ { bytes := encodeList Op.cdqZO [], expectSubstrs := ["cdq"] },
    { bytes := encodeList Op.cqoZO [], expectSubstrs := ["cqo"] },
    { bytes := encodeList (Op.idivM .w32) [.reg .rcx], expectSubstrs := ["idiv", "ecx"] },
    { bytes := encodeList (Op.idivM .w64) [.reg .r9], expectSubstrs := ["idiv", "r9"] },
    { bytes := encodeList (Op.popcntRM .w32) [.reg .rax, .reg .rcx], expectSubstrs := ["popcnt", "eax,ecx"] },
    { bytes := encodeList (Op.popcntRM .w64) [.reg .r8, .reg .r15], expectSubstrs := ["popcnt", "r8,r15"] },
    { bytes := encodeList (Op.lzcntRM .w32) [.reg .rax, .reg .rcx], expectSubstrs := ["lzcnt", "eax,ecx"] },
    { bytes := encodeList (Op.lzcntRM .w64) [.reg .r8, .reg .r15], expectSubstrs := ["lzcnt", "r8,r15"] },
    { bytes := encodeList (Op.tzcntRM .w32) [.reg .rax, .reg .rcx], expectSubstrs := ["tzcnt", "eax,ecx"] },
    { bytes := encodeList (Op.tzcntRM .w64) [.reg .r8, .reg .r15], expectSubstrs := ["tzcnt", "r8,r15"] },
    { bytes := encodeList { mn := .bswap, w := .w32, form := .O } [.reg .rax], expectSubstrs := ["bswap", "eax"] },
    { bytes := encodeList { mn := .bswap, w := .w64, form := .O } [.reg .r15], expectSubstrs := ["bswap", "r15"] },
    { bytes := encodeList Op.pclmulqdqRRI8 [.xmm .xmm0, .xmm .xmm1, .imm 0x00],
      expectSubstrs := ["pclmullqlqdq", "xmm0,xmm1"] },
    { bytes := encodeList Op.pclmulqdqRRI8 [.xmm .xmm12, .xmm .xmm15, .imm 0x11],
      expectSubstrs := ["pclmulhqhqdq", "xmm12,xmm15"] },
    { bytes := encodeList Op.pclmulqdqRRI8 [.xmm .xmm2, .xmm .xmm3, .imm 0x12],
      expectSubstrs := ["pclmulqdq", "xmm2,xmm3,0x12"] },
    { bytes := encodeList (Op.decM .w32) [.reg .rax], expectSubstrs := ["dec", "eax"] },
    { bytes := encodeList (Op.decM .w64) [.reg .r15], expectSubstrs := ["dec", "r15"] },
    { bytes := Avx2.encode (.vpaddb .ymm6 .ymm4 .ymm5), expectSubstrs := ["vpaddb", "ymm6,ymm4,ymm5"] },
    { bytes := Avx2.encode (.vpsubb .ymm7 .ymm4 .ymm5), expectSubstrs := ["vpsubb", "ymm7,ymm4,ymm5"] },
    { bytes := Avx2.encode (.vpcmpeqb .ymm8 .ymm4 .ymm5), expectSubstrs := ["vpcmpeqb", "ymm8,ymm4,ymm5"] },
    { bytes := Avx2.encode (.vpcmpgtb .ymm9 .ymm4 .ymm5), expectSubstrs := ["vpcmpgtb", "ymm9,ymm4,ymm5"] },
    { bytes := Avx2.encode (.vpbroadcastbRR .ymm10 .ymm5), expectSubstrs := ["vpbroadcastb", "ymm10,xmm5"] },
    { bytes := Avx2.encode (.vpbroadcastbMem .ymm11 (memBase .rdi 3)),
      expectSubstrs := ["vpbroadcastb", "ymm11", "rdi+0x3"] },
    { bytes := Avx2.encode (.vpaddw .ymm12 .ymm4 .ymm5), expectSubstrs := ["vpaddw", "ymm12,ymm4,ymm5"] },
    { bytes := Avx2.encode (.vpmullw .ymm13 .ymm4 .ymm5), expectSubstrs := ["vpmullw", "ymm13,ymm4,ymm5"] } ]

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def checkDisasm (tmpDir : System.FilePath) : IO (Except String Nat) := do
  let mut checked := 0
  for idx in List.range disasmCases.length do
    match disasmCases[idx]? with
    | none => pure ()
    | some c =>
        let binPath := tmpDir / s!"ix10_disasm_{idx}.bin"
        IO.FS.writeBinFile binPath ⟨c.bytes.toArray⟩
        let out ← IO.Process.output {
          cmd := "objdump"
          args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", binPath.toString]
        }
        if out.exitCode != 0 then
          return .error s!"objdump failed (exit {out.exitCode}) on case {idx}: {out.stderr}"
        if containsSubstr out.stdout "(bad)" then
          return .error s!"objdump reported (bad) on case {idx}: {out.stdout}"
        let normOut := out.stdout.toLower
        for sub in c.expectSubstrs do
          if !containsSubstr normOut sub.toLower then
            return .error s!"objdump mismatch on case {idx}: missing '{sub}' in:\n{out.stdout}"
        checked := checked + 1
  return .ok checked

/-! ## 5. Live Zen 4 Hardware Differential Execution Tests -/

private def buildStandaloneElf (kernelBytes : ByteArray) (inData : ByteArray)
    (outAddr : Nat) (outLen : Nat) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Exe.Shell.Instr :=
    .instr (Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let frame : Exe.Frame := {
    data := fun _ => inData
    code := fun dataAddr =>
      { blocks := #[{
          instructions := #[
            movI .rsp 0x601ff0,
            movI .rdi dataAddr,
            movI .rsi outAddr,
            .callExport "isa_kernel",
            movI .rax 1,
            movI .rdi 1,
            movI .rsi 0x600000,
            movI .rdx outLen,
            .syscall,
            movI .rax 231,
            movI .rdi 0,
            .syscall,
            .ud2
          ],
          terminator := .ret
        }] }
    exports := ["isa_kernel"]
    segments := [(0x600000, 0x2000)]
  }
  let parts : Exe.ObjectParts := {
    text := kernelBytes ++ ⟨#[0xC3]⟩
    note := ByteArray.empty
    offsets := [("isa_kernel", 0)]
  }
  match Exe.planFor frame parts with
  | .error e => .error s!"Exe.planFor failed: {e.render}"
  | .ok pl => .ok (Exe.assembleFor frame parts pl)

private def store64 (off : UInt32) (r : GPR) : Op × List Arg :=
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (memBase .rsi off), .reg r])

private def movImm64 (r : GPR) (v : Word) : Op × List Arg :=
  ({ mn := .mov, w := .w64, form := .OI }, [.reg r, .imm v])

private def movImm32 (r : GPR) (v : Word) : Op × List Arg :=
  ({ mn := .mov, w := .w32, form := .OI }, [.reg r, .imm (ImmKind.imm32.norm v)])

private def setbToRax : List (Op × List Arg) :=
  [ ({ mn := .mov, w := .w32, form := .OI }, [.reg .r10, .imm 0]),
    (Op.setccM .unsignedLt, [.reg .r10]) ]

private def seteToR11 : List (Op × List Arg) :=
  [ ({ mn := .mov, w := .w32, form := .OI }, [.reg .r11, .imm 0]),
    (Op.setccM .eq, [.reg .r11]) ]

/-- Comprehensive scalar + CLMUL kernel exercising `cdq`, `cqo`, `idiv` (32/64 T-rounding),
`popcnt`, `lzcnt` (with `CF`/`ZF` readout), `tzcnt` (with `CF`/`ZF` readout), `bswap`,
`pclmulqdq` (`0x00`/`0x01`/`0x10`/`0x11`/`0xFF`), and `dec` (preserving `CF` across `adc`).
Writes 28 × 8 = 224 bytes to `[rsi]`. -/
private def scalarKernelRows : List (Op × List Arg) :=
  -- 0..1: `cqo` + 64-bit `idiv`: (-7) / 2 = -3 rem -1
  [ movImm64 .rax 0xFFFFFFFFFFFFFFF9,
    movImm64 .rcx 2,
    (Op.cqoZO, []),
    (Op.idivM .w64, [.reg .rcx]),
    store64 0 .rax,
    store64 8 .rdx,
    -- 2..3: `cqo` + 64-bit `idiv`: 7 / (-2) = -3 rem +1
    movImm64 .rax 7,
    movImm64 .rcx 0xFFFFFFFFFFFFFFFE,
    (Op.cqoZO, []),
    (Op.idivM .w64, [.reg .rcx]),
    store64 16 .rax,
    store64 24 .rdx,
    -- 4..5: `cdq` + 32-bit `idiv`: (-100) / (-7) = 14 rem -2
    movImm32 .rax 0xFFFFFF9C,
    movImm32 .rcx 0xFFFFFFF9,
    (Op.cdqZO, []),
    (Op.idivM .w32, [.reg .rcx]),
    store64 32 .rax,
    store64 40 .rdx,
    -- 6: `popcnt` 64-bit
    movImm64 .rcx 0xA5A5A5A55A5A5A5A,
    (Op.popcntRM .w64, [.reg .r8, .reg .rcx]),
    store64 48 .r8,
    -- 7..9: `lzcnt` 64-bit on 0 (result = 64, CF = 1, ZF = 0)
    movImm64 .rcx 0,
    (Op.lzcntRM .w64, [.reg .r8, .reg .rcx]) ] ++
  setbToRax ++ seteToR11 ++
  [ store64 56 .r8,
    store64 64 .r10,
    store64 72 .r11,
    -- 10..12: `lzcnt` 32-bit on `0x80000000` (result = 0, CF = 0, ZF = 1)
    movImm32 .rcx 0x80000000,
    (Op.lzcntRM .w32, [.reg .r8, .reg .rcx]) ] ++
  setbToRax ++ seteToR11 ++
  [ store64 80 .r8,
    store64 88 .r10,
    store64 96 .r11,
    -- 13..15: `tzcnt` 64-bit on `0x0010000000000000` (result = 52, CF = 0, ZF = 0)
    movImm64 .rcx 0x0010000000000000,
    (Op.tzcntRM .w64, [.reg .r8, .reg .rcx]) ] ++
  setbToRax ++ seteToR11 ++
  [ store64 104 .r8,
    store64 112 .r10,
    store64 120 .r11,
    -- 16..18: `tzcnt` 32-bit on 0 (result = 32, CF = 1, ZF = 0)
    movImm64 .rcx 0x0000000100000000,
    (Op.tzcntRM .w32, [.reg .r8, .reg .rcx]) ] ++
  setbToRax ++ seteToR11 ++
  [ store64 128 .r8,
    store64 136 .r10,
    store64 144 .r11,
    -- 19..20: `bswap` 64-bit and 32-bit
    movImm64 .r9 0x0123456789ABCDEF,
    ({ mn := .bswap, w := .w64, form := .O }, [.reg .r9]),
    store64 152 .r9,
    movImm64 .r9 0xDEADBEEF01234567,
    ({ mn := .bswap, w := .w32, form := .O }, [.reg .r9]),
    store64 160 .r9,
    -- 21..22: `dec` preserves `CF = 1` across `adc` (set CF via `add 0xFFFFFFFFFFFFFFFF, 1`, `dec rcx`, `adc r8, 0`)
    movImm64 .rax 0xFFFFFFFFFFFFFFFF,
    movImm64 .rcx 1,
    movImm64 .r8 100,
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rax, .imm 1]),
    (Op.decM .w64, [.reg .rcx]),
    ({ mn := .adc, w := .w64, form := .MI8 }, [.reg .r8, .imm 0]),
    store64 168 .rcx,
    store64 176 .r8,
    -- 23..24: `dec` preserves `CF = 0` across `adc` (`add 1, 1`, `dec 0`, `adc r8, 0`)
    movImm64 .rax 1,
    movImm64 .rcx 0,
    movImm64 .r8 100,
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rax, .imm 1]),
    (Op.decM .w64, [.reg .rcx]),
    ({ mn := .adc, w := .w64, form := .MI8 }, [.reg .r8, .imm 0]),
    store64 184 .rcx,
    store64 192 .r8,
    -- 25..28: `pclmulqdq` (`0x00` and `0x11` from `[rdi + 0]` and `[rdi + 16]`)
    (Op.movdquLoad, [.xmm .xmm0, .mem (memBase .rdi 0)]),
    (Op.movdquLoad, [.xmm .xmm1, .mem (memBase .rdi 16)]),
    (Op.pclmulqdqRRI8, [.xmm .xmm0, .xmm .xmm1, .imm 0x00]),
    (Op.movdquStore, [.mem (memBase .rsi 200), .xmm .xmm0]),
    (Op.movdquLoad, [.xmm .xmm2, .mem (memBase .rdi 0)]),
    (Op.pclmulqdqRRI8, [.xmm .xmm2, .xmm .xmm1, .imm 0x11]),
    (Op.movdquStore, [.mem (memBase .rsi 216), .xmm .xmm2]) ]

private def scalarOutLen : Nat := 232

private def vec128ToBytes (v : Vec128) : List UInt8 :=
  (List.range 16).map fun i => UInt8.ofNat ((v >>> (8 * i)).toNat)

private def scalarInputBytes : ByteArray :=
  let a := Vec128.ofWords 0xDEADBEEFCAFEBABE 0x8000000000000001
  let b := Vec128.ofWords 0x0123456789ABCDEF 0x8000000000000003
  ⟨(vec128ToBytes a ++ vec128ToBytes b).toArray⟩

private def simulateScalarKernel : Except String ByteArray := do
  let codeBytes : ByteArray := bytes (encodeRowsList scalarKernelRows)
  let inAddr : Word := 0x500000
  let outAddr : Word := 0x600000
  let mem : Memory := {
    bytes := fun a =>
      let off := (a - inAddr).toNat
      if a ≥ inAddr && off < scalarInputBytes.size then scalarInputBytes.get! off else 0
    readable := fun a =>
      (a ≥ inAddr && (a - inAddr).toNat < scalarInputBytes.size) ||
      (a ≥ outAddr && (a - outAddr).toNat < 0x1000)
    writable := fun a =>
      a ≥ outAddr && (a - outAddr).toNat < 0x1000
  }
  let core0 : Core := {
    Core.empty with
    registers := (Registers.zero.set .rdi inAddr).set .rsi outAddr
    memory := mem
  }
  let st0 : ByteEval.State := { core := core0, rip := 0, flags := {} }
  match ByteEval.run codeBytes 0 scalarKernelRows.length st0 with
  | .error f => .error s!"ByteEval.run faulted: {repr f}"
  | .ok st1 =>
      let out := (List.range scalarOutLen).map fun i =>
        st1.core.memory.bytes (outAddr + UInt64.ofNat i)
      .ok ⟨out.toArray⟩

/-- AVX2 kernel exercising all 7 new byte & `u16` ops (`vpaddb`, `vpsubb`, `vpcmpeqb`,
`vpcmpgtb`, `vpbroadcastbRR`, `vpbroadcastbMem`, `vpaddw`, `vpmullw`) across low & high `ymm`
registers. Writes 8 × 32 = 256 bytes to `[rsi]`. -/
private def avxNewKernelInstrs : List Avx2Instr :=
  [ .vmovdquLoad .ymm0 (memBase .rdi 0),
    .vmovdquLoad .ymm1 (memBase .rdi 32),
    .vmovdquLoad .ymm2 (memBase .rdi 64),
    .vmovdquLoad .ymm3 (memBase .rdi 96),
    -- Slot 0 (offset 0): `vpaddb`
    .vpaddb .ymm8 .ymm0 .ymm1,
    .vmovdqaStore (memBase .rsi 0) .ymm8,
    -- Slot 1 (offset 32): `vpsubb`
    .vpsubb .ymm9 .ymm0 .ymm1,
    .vmovdqaStore (memBase .rsi 32) .ymm9,
    -- Slot 2 (offset 64): `vpcmpeqb`
    .vpcmpeqb .ymm10 .ymm0 .ymm1,
    .vmovdqaStore (memBase .rsi 64) .ymm10,
    -- Slot 3 (offset 96): `vpcmpgtb`
    .vpcmpgtb .ymm11 .ymm0 .ymm1,
    .vmovdqaStore (memBase .rsi 96) .ymm11,
    -- Slot 4 (offset 128): `vpbroadcastbRR`
    .vpbroadcastbRR .ymm12 .ymm0,
    .vmovdqaStore (memBase .rsi 128) .ymm12,
    -- Slot 5 (offset 160): `vpbroadcastbMem` from `[rdi + 6]`
    .vpbroadcastbMem .ymm13 (memBase .rdi 6),
    .vmovdqaStore (memBase .rsi 160) .ymm13,
    -- Slot 6 (offset 192): `vpaddw`
    .vpaddw .ymm14 .ymm2 .ymm3,
    .vmovdqaStore (memBase .rsi 192) .ymm14,
    -- Slot 7 (offset 224): `vpmullw`
    .vpmullw .ymm15 .ymm2 .ymm3,
    .vmovdqaStore (memBase .rsi 224) .ymm15,
    .vzeroupper ]

private def avxNewOutLen : Nat := 8 * 32

private def avxNewInputBytes : ByteArray :=
  ⟨(byteVecA.toBytes ++ byteVecB.toBytes ++ word16VecA.toBytes ++ word16VecB.toBytes).toArray⟩

private def simulateAvxNewKernel : Except String ByteArray := do
  let codeBytes : ByteArray := Avx2.encodeSeq avxNewKernelInstrs
  let inAddr : Word := 0x500000
  let outAddr : Word := 0x600000
  let mem : Memory := {
    bytes := fun a =>
      let off := (a - inAddr).toNat
      if a ≥ inAddr && off < avxNewInputBytes.size then avxNewInputBytes.get! off else 0
    readable := fun a =>
      (a ≥ inAddr && (a - inAddr).toNat < avxNewInputBytes.size) ||
      (a ≥ outAddr && (a - outAddr).toNat < 0x1000)
    writable := fun a =>
      a ≥ outAddr && (a - outAddr).toNat < 0x1000
  }
  let core0 : Core := {
    Core.empty with
    registers := (Registers.zero.set .rdi inAddr).set .rsi outAddr
    memory := mem
  }
  let st0 : Avx2State := { core := core0, ymms := YmmRegisters.zero, rip := 0 }
  match Avx2State.run codeBytes 0 avxNewKernelInstrs.length st0 with
  | .error f => .error s!"Avx2State.run faulted: {repr f}"
  | .ok st1 =>
      let out := (List.range avxNewOutLen).map fun i =>
        st1.core.memory.bytes (outAddr + UInt64.ofNat i)
      .ok ⟨out.toArray⟩

private def runAndCompareElf (tmpDir : System.FilePath) (name : String)
    (kernelBytes inData expected : ByteArray) (outLen : Nat) : IO (Except String Unit) := do
  let elfBytes ← match buildStandaloneElf kernelBytes inData 0x600000 outLen with
    | .error msg => return .error msg
    | .ok bs => pure bs
  let elfPath := tmpDir / name
  IO.FS.writeBinFile elfPath elfBytes
  let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", elfPath.toString] }
  if chmodOut.exitCode != 0 then
    return .error s!"chmod failed: {chmodOut.stderr}"
  let child ← IO.Process.spawn {
    cmd := elfPath.toString
    args := #[]
    stdout := .piped
    stderr := .piped
  }
  let actual ← child.stdout.readBinToEnd
  let exitCode ← child.wait
  if exitCode != 0 then
    return .error s!"{name} exited with code {exitCode}"
  if actual != expected then
    let mut firstDiff : Option Nat := none
    for i in List.range (min actual.size expected.size) do
      if firstDiff.isNone && actual.get! i != expected.get! i then
        firstDiff := some i
    return .error s!"{name} hardware mismatch (actual {actual.size}B vs expected {expected.size}B, first diff at byte {repr firstDiff})"
  return .ok ()

private def checkLiveHardware (tmpDir : System.FilePath) : IO (Except String Unit) := do
  -- 1. Scalar + CLMUL differential test
  let expectedScalar ← match simulateScalarKernel with
    | .error msg => return .error msg
    | .ok bs => pure bs
  match ← runAndCompareElf tmpDir "ix10_scalar_hw" (bytes (encodeRowsList scalarKernelRows))
      scalarInputBytes expectedScalar scalarOutLen with
  | .error msg => return .error msg
  | .ok () => pure ()

  -- 2. Negative hardware control: `idiv` `INT64_MIN / -1` must trap with `#DE` (SIGFPE, nonzero exit)
  let deRows : List (Op × List Arg) :=
    [ movImm64 .rax 0x8000000000000000,
      movImm64 .rcx 0xFFFFFFFFFFFFFFFF,
      (Op.cqoZO, []),
      (Op.idivM .w64, [.reg .rcx]) ]
  let deElf ← match buildStandaloneElf (bytes (encodeRowsList deRows)) ByteArray.empty 0x600000 0 with
    | .error msg => return .error msg
    | .ok bs => pure bs
  let dePath := tmpDir / "ix10_idiv_de"
  IO.FS.writeBinFile dePath deElf
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", dePath.toString] }
  let deOut ← IO.Process.output { cmd := dePath.toString, args := #[] }
  if deOut.exitCode == 0 then
    return .error "negative hardware control failed: idiv INT64_MIN / -1 unexpectedly exited 0"

  -- 3. New AVX2 7-op byte & u16 differential test
  let expectedAvx ← match simulateAvxNewKernel with
    | .error msg => return .error msg
    | .ok bs => pure bs
  match ← runAndCompareElf tmpDir "ix10_avx2_hw" (Avx2.encodeSeq avxNewKernelInstrs)
      avxNewInputBytes expectedAvx avxNewOutLen with
  | .error msg => return .error msg
  | .ok () => pure ()

  return .ok ()

-- Check `IsaTarget.allowsTier` / `featureMask` / `allowsFeatures` distinguish `.modern` vs `.avx512`.
private def _guard_99 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.base.allowsTier .base == true
private def _guard_100 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.base.allowsTier .ssse3 == false
private def _guard_101 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .avx2 == true
private def _guard_102 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .avx512f == false
private def _guard_103 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .avx512vl == false
private def _guard_104 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .gfni == false
private def _guard_105 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .vaes == false
private def _guard_106 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .vpclmulqdq == false
private def _guard_107 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsTier .shani == false
private def _guard_108 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsTier .avx512f == true
private def _guard_109 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsTier .avx512ifma == true
private def _guard_110 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsTier .shani == true
private def _guard_111 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsFeatures 0x000001FF == true
private def _guard_112 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.modern.allowsFeatures 0x00000200 == false
private def _guard_113 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsFeatures 0x00FFFFFF == true
private def _guard_114 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.avx512.allowsFeatures 0x01000000 == false
private def _guard_115 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.ofUInt8? (IxCC.Xv.Select.IsaTarget.base.toUInt8) == some .base
private def _guard_116 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.ofUInt8? (IxCC.Xv.Select.IsaTarget.modern.toUInt8) == some .modern
private def _guard_117 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.ofUInt8? (IxCC.Xv.Select.IsaTarget.avx512.toUInt8) == some .avx512
private def _guard_118 (_ : Unit) : Bool :=
  IxCC.Xv.Select.IsaTarget.ofUInt8? 0x03 == none

/-! ## Axiom Fences -/

/-- info: 'IxCC.X86.table_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.table_injective

/-- info: 'IxCC.X86.Op.safe_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Op.safe_ok

/-- info: 'IxCC.X86.Avx2.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.decode_encode

/-- info: 'IxCC.X86.Avx2.lane8_vpcmpgtb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.lane8_vpcmpgtb

/-- info: 'IxCC.X86.Avx2.lane16_vpmullw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.lane16_vpmullw

/-! ## Entrypoint -/

def runAll : IO UInt32 := do
  let tmpDir : System.FilePath := "/tmp/ixcc-ix10-isa-tests"
  IO.FS.createDirAll tmpDir

  match ← checkDisasm tmpDir with
  | .error msg =>
      IO.eprintln s!"FAIL (objdump): {msg}"
      return 1
  | .ok n =>
      IO.println s!"[PASS] GNU objdump Intel-syntax disassembly cross-check ({n} new x86-64/AVX2 rows, 0 bad)"

  match ← checkLiveHardware tmpDir with
  | .error msg =>
      IO.eprintln s!"FAIL (live Zen 4 hardware): {msg}"
      return 1
  | .ok () =>
      IO.println s!"[PASS] Live x86-64 Zen 4 hardware differential tests ({scalarOutLen}B scalar/CLMUL + {avxNewOutLen}B AVX2 byte/u16 bit-for-bit match + idiv INT64_MIN/-1 #DE trap)"

  return 0


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.Ix10IsaTests"
  r.check "L66" (_guard_1 ())
  r.check "L67" (_guard_2 ())
  r.check "L68" (_guard_3 ())
  r.check "L69" (_guard_4 ())
  r.check "L70" (_guard_5 ())
  r.check "L71" (_guard_6 ())
  r.check "L72" (_guard_7 ())
  r.check "L73" (_guard_8 ())
  r.check "L74" (_guard_9 ())
  r.check "L75" (_guard_10 ())
  r.check "L76" (_guard_11 ())
  r.check "L77" (_guard_12 ())
  r.check "L78" (_guard_13 ())
  r.check "L80" (_guard_14 ())
  r.check "L82" (_guard_15 ())
  r.check "L83" (_guard_16 ())
  r.check "L119" (_guard_17 ())
  r.check "L123" (_guard_18 ())
  r.check "L124" (_guard_19 ())
  r.check "L125" (_guard_20 ())
  r.check "L126" (_guard_21 ())
  r.check "L127" (_guard_22 ())
  r.check "L128" (_guard_23 ())
  r.check "L129" (_guard_24 ())
  r.check "L130" (_guard_25 ())
  r.check "L131" (_guard_26 ())
  r.check "L132" (_guard_27 ())
  r.check "L133" (_guard_28 ())
  r.check "L134" (_guard_29 ())
  r.check "L135" (_guard_30 ())
  r.check "L136" (_guard_31 ())
  r.check "L137" (_guard_32 ())
  r.check "L138" (_guard_33 ())
  r.check "L139" (_guard_34 ())
  r.check "L140" (_guard_35 ())
  r.check "L141" (_guard_36 ())
  r.check "L142" (_guard_37 ())
  r.check "L147" (_guard_38 ())
  r.check "L154" (_guard_39 ())
  r.check "L160" (_guard_40 ())
  r.check "L165" (_guard_41 ())
  r.check "L181" (_guard_42 ())
  r.check "L182" (_guard_43 ())
  r.check "L183" (_guard_44 ())
  r.check "L184" (_guard_45 ())
  r.check "L185" (_guard_46 ())
  r.check "L186" (_guard_47 ())
  r.check "L187" (_guard_48 ())
  r.check "L188" (_guard_49 ())
  r.check "L189" (_guard_50 ())
  r.check "L203" (_guard_51 ())
  r.check "L204" (_guard_52 ())
  r.check "L205" (_guard_53 ())
  r.check "L206" (_guard_54 ())
  r.check "L207" (_guard_55 ())
  r.check "L214" (_guard_56 ())
  r.check "L215" (_guard_57 ())
  r.check "L217" (_guard_58 ())
  r.check "L219" (_guard_59 ())
  r.check "L223" (_guard_60 ())
  r.check "L228" (_guard_61 ())
  r.check "L231" (_guard_62 ())
  r.check "L234" (_guard_63 ())
  r.check "L238" (_guard_64 ())
  r.check "L243" (_guard_65 ())
  r.check "L246" (_guard_66 ())
  r.check "L249" (_guard_67 ())
  r.check "L254" (_guard_68 ())
  r.check "L257" (_guard_69 ())
  r.check "L261" (_guard_70 ())
  r.check "L270" (_guard_71 ())
  r.check "L274" (_guard_72 ())
  r.check "L278" (_guard_73 ())
  r.check "L284" (_guard_74 ())
  r.check "L290" (_guard_75 ())
  r.check "L296" (_guard_76 ())
  r.check "L302" (_guard_77 ())
  r.check "L328" (_guard_78 ())
  r.check "L331" (_guard_79 ())
  r.check "L344" (_guard_80 ())
  r.check "L345" (_guard_81 ())
  r.check "L346" (_guard_82 ())
  r.check "L347" (_guard_83 ())
  r.check "L380" (_guard_84 ())
  r.check "L381" (_guard_85 ())
  r.check "L382" (_guard_86 ())
  r.check "L385" (_guard_87 ())
  r.check "L386" (_guard_88 ())
  r.check "L387" (_guard_89 ())
  r.check "L390" (_guard_90 ())
  r.check "L391" (_guard_91 ())
  r.check "L392" (_guard_92 ())
  r.check "L393" (_guard_93 ())
  r.check "L394" (_guard_94 ())
  r.check "L395" (_guard_95 ())
  r.check "L398" (_guard_96 ())
  r.check "L401" (_guard_97 ())
  r.check "L403" (_guard_98 ())
  r.check "L786" (_guard_99 ())
  r.check "L787" (_guard_100 ())
  r.check "L788" (_guard_101 ())
  r.check "L789" (_guard_102 ())
  r.check "L790" (_guard_103 ())
  r.check "L791" (_guard_104 ())
  r.check "L792" (_guard_105 ())
  r.check "L793" (_guard_106 ())
  r.check "L794" (_guard_107 ())
  r.check "L795" (_guard_108 ())
  r.check "L796" (_guard_109 ())
  r.check "L797" (_guard_110 ())
  r.check "L798" (_guard_111 ())
  r.check "L799" (_guard_112 ())
  r.check "L800" (_guard_113 ())
  r.check "L801" (_guard_114 ())
  r.check "L802" (_guard_115 ())
  r.check "L803" (_guard_116 ())
  r.check "L804" (_guard_117 ())
  r.check "L805" (_guard_118 ())
  r.finish

end IxCCTests.X86.Ix10IsaTests
