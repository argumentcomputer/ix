/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxCC.X86.Exe.Thread.WhirProverElfRef

/-!
# `IxCC.X86.Exe.Thread.WhirProverElfAsm`: Multi-Threaded x86-64 WHIR Machine Code & ELF Builder

Sections 3–6 factored out of `WhirProverElf` (keeping the exact `IxCC.X86.Exe.Thread.WhirProverElf`
namespace).
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.WhirProverElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxMP.Field

/-! ## Section 3: Compact Two-Pass Labeled Integer x86-64 Assembler (Zero HW FP!) -/

section Asm

private inductive AsmItem where
  | raw (bs : List UInt8)
  | label (name : String)
  | jmp (target : String)
  | jcc (cc : UInt8) (target : String)
  | call (target : String)

private def AsmItem.byteLen : AsmItem → Nat
  | .raw bs => bs.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5

private def le32Signed (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 32 : Int)).toNat
  [UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256),
   UInt8.ofNat ((u / 65536) % 256), UInt8.ofNat ((u / 16777216) % 256)]

private def collectStep (acc : Nat × List (String × Nat)) (it : AsmItem) : Nat × List (String × Nat) :=
  match it with
  | .label s => (acc.1, (s, acc.1) :: acc.2)
  | _ => (acc.1 + it.byteLen, acc.2)

private def collectLabels (items : List AsmItem) : List (String × Nat) :=
  (items.foldl collectStep (0, [])).2

private def lookupLabel (tbl : List (String × Nat)) (name : String) : Nat :=
  match tbl.find? (fun p => p.1 == name) with
  | some (_, off) => off
  | none => 0

private def assembleStep (tbl : List (String × Nat)) (st : Nat × List (List UInt8)) (it : AsmItem) :
    Nat × List (List UInt8) :=
  let pos := st.1
  match it with
  | .label _ => st
  | .raw bs => (pos + bs.length, bs :: st.2)
  | .jmp t =>
      let next := pos + 5
      let tgt := lookupLabel tbl t
      (next, (0xE9 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
  | .jcc cc t =>
      let next := pos + 6
      let tgt := lookupLabel tbl t
      (next, (0x0F :: (0x80 + cc) :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
  | .call t =>
      let next := pos + 5
      let tgt := lookupLabel tbl t
      (next, (0xE8 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)

private def assemble (items : List AsmItem) : List UInt8 × List (String × Nat) :=
  let tbl := collectLabels items
  let (_, revChunks) := items.foldl (assembleStep tbl) (0, [])
  (revChunks.reverse.flatten, tbl)

private def opE (o : Op) (args : List Arg) : AsmItem := .raw (Encode.encodeList o args)
private def insE : IxCC.X86.Instr → AsmItem
  | .op o args => opE o args
  | _ => .raw []

private def mkAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def mov32I (r : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.mov .w32 r (.imm v.toUInt64))
private def mov64R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w64, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w64 d (.reg s))
private def mov32R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w32, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w32 d (.reg s))
private def ld64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w8 d a)
private def st64 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w64 a s)
private def st32 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w32 a s)
private def st8 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w8 a s)
private def lea64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.lea d a)
private def add64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.reg s))
private def sub64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.reg s))
private def and64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .and .w64 d (.reg s))
private def or64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .or .w64 d (.reg s))
private def xor64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w64 d (.reg s))
private def xor32R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w32 d (.reg s))
private def add64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.imm (Int32.ofInt v).toUInt32))
private def and64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .and .w64 d (.imm (Int32.ofInt v).toUInt32))
private def xor64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w64 d (.imm (Int32.ofInt v).toUInt32))
private def imul64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.imul .w64 d s)
private def imul64I (d s : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.imulImm .w64 d s (UInt32.ofNat v))
private def mul64R (s : GPR) : AsmItem := opE (Op.mulM .w64) [.reg s]
private def shl64I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shl, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shr64I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shr, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shl64CL (d : GPR) : AsmItem := opE { mn := .shl, w := .w64, form := .MC } [.reg d]
private def shr64CL (d : GPR) : AsmItem := opE { mn := .shr, w := .w64, form := .MC } [.reg d]
private def cmp64R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w64, form := .MR } [.reg l, .reg r]
private def cmp32R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w32, form := .MR } [.reg l, .reg r]
private def cmp64I (l : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w64 (.reg l) (Int64.ofInt v).toUInt64))
private def test64R (l r : GPR) : AsmItem := opE { mn := .test, w := .w64, form := .MR } [.reg l, .reg r]
private def pushR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.push r)
private def popR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.pop r)
private def retI : AsmItem := opE Op.retZO []
private def syscallI : AsmItem := .raw [0x0F, 0x05]

private def ccB  : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE  : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA  : UInt8 := 0x07

/-! ## Section 4: Per-Thread Heap & Shared Prover Arena Offsets -/

-- Thread-private heap offsets (base in `rbp`, 128 KiB per thread, strictly disjoint across threads)
private def regB2V            : Nat := 0x0000 -- 1024 B (16 × 64 B)
private def regB2M            : Nat := 0x0400 -- 1024 B (16 × 64 B)
private def regB2H            : Nat := 0x0800 -- 512 B  (8 × 64 B)
private def regB2Blk          : Nat := 0x0A00 -- 128 B
private def regB2Msg          : Nat := 0x0B00 -- 512 B
private def regTmp0           : Nat := 0x0D00 -- 256 B
private def regTmp1           : Nat := 0x0E00 -- 256 B
private def regTmp2           : Nat := 0x0F00 -- 256 B
private def regNThreads       : Nat := 0x1000
private def regTid            : Nat := 0x1008
private def regZkFlag         : Nat := 0x1010
private def regSeedBytesArg   : Nat := 0x1018
private def regBarrierGen     : Nat := 0x1020
private def regNumR0Cols      : Nat := 0x1028 -- 2 or 7
private def regNR0            : Nat := 0x1030 -- 256 or 512
private def regLogDom0        : Nat := 0x1038 -- 11 or 12
private def regDomN0          : Nat := 0x1040 -- 2048 or 4096
private def regLogLeaves0     : Nat := 0x1048 -- 9 or 10
private def regNumLeaves0     : Nat := 0x1050 -- 512 or 1024
private def regPayloadBytes0  : Nat := 0x1058 -- 64 or 224
private def regLogDom1        : Nat := 0x1060 -- 10 or 11
private def regDomN1          : Nat := 0x1068 -- 1024 or 2048
private def regLogLeaves1     : Nat := 0x1070 -- 8 or 9
private def regNumLeaves1     : Nat := 0x1078 -- 256 or 512
private def regResLen         : Nat := 0x1080 -- 16 or 32
private def regFln            : Nat := 0x1088 -- 4 or 5
private def regLeafInitPtr    : Nat := 0x1090
private def regCompInitPtr    : Nat := 0x1098
private def regOpenQCount     : Nat := 0x10A0
private def regOpenPayBytes   : Nat := 0x10A8
private def regLeafBuf8       : Nat := 0x1200 -- 3072 B (8 × 384 B, supports up to 3 blocks = 384 B!)
private def regCsprngH1       : Nat := 0x1E00 -- 64 B
private def regCsprngOut      : Nat := 0x1E40 -- 64 B
private def regSubSeed32      : Nat := 0x1E80 -- 64 B

-- Shared prover arena offsets (base in `r14 = proverSharedArenaBase = 0x0180_0000_0000`, 2 MiB)
private def arMasterSeed32    : Nat := 0x00000 -- 64 B (zeroized before worker exit!)
private def arSeedMixH1       : Nat := 0x00040 -- 64 B (zeroized before worker exit!)
private def arSaltH1_0        : Nat := 0x00080 -- 64 B (zeroized before worker exit!)
private def arSaltH1_1        : Nat := 0x000C0 -- 64 B (zeroized before worker exit!)
private def arChalState       : Nat := 0x00100 -- 64 B
private def arChalRound       : Nat := 0x00140 -- 8 B
private def arChalPendLen     : Nat := 0x00148 -- 8 B
private def arChalSqzCtr      : Nat := 0x00150 -- 8 B
private def arChalOutPos      : Nat := 0x00158 -- 8 B
private def arChalOutWords    : Nat := 0x00180 -- 64 B
private def arChalPending     : Nat := 0x00200 -- 512 B
private def arRoot0           : Nat := 0x00400 -- 64 B
private def arRoot1           : Nat := 0x00440 -- 64 B
private def arMaskTarget      : Nat := 0x00480 -- 40 B
private def arZookRho         : Nat := 0x004C0 -- 40 B
private def arBatchGamma      : Nat := 0x00500 -- 40 B
private def arClaim           : Nat := 0x00540 -- 40 B
private def arCombRand        : Nat := 0x00580 -- 40 B
private def arShiftRand       : Nat := 0x005C0 -- 40 B
private def arOod0Pts         : Nat := 0x00600 -- 80 B
private def arOod0Vals        : Nat := 0x00680 -- 80 B
private def arOod1Pts         : Nat := 0x00700 -- 80 B
private def arOod1Vals        : Nat := 0x00780 -- 80 B
private def arRoundAlphas     : Nat := 0x00800 -- 80 B
private def arCurAlpha        : Nat := 0x00880 -- 40 B
private def arCurN            : Nat := 0x008C0 -- 8 B
private def arFrontCursor     : Nat := 0x008C8 -- 8 B
private def arOpen0Len        : Nat := 0x008D0 -- 8 B
private def arOpen1Len        : Nat := 0x008D8 -- 8 B
private def arQueries0        : Nat := 0x00900 -- 64 B
private def arQueries1        : Nat := 0x00940 -- 64 B
private def arFrontierA       : Nat := 0x00980 -- 64 B
private def arFrontierB       : Nat := 0x009C0 -- 64 B
private def arUniqIdx         : Nat := 0x00A00 -- 64 B
private def arFoldedPts       : Nat := 0x00A80 -- 256 B (6 × 40 B = 240 B)
private def arFoldedVals      : Nat := 0x00B80 -- 256 B (6 × 40 B = 240 B)
private def arScPartials      : Nat := 0x00C80 -- 512 B (4 × 128 B)
private def arLaneVals        : Nat := 0x00E80 -- 256 B (4 × 40 B = 160 B)
private def arSibTmp          : Nat := 0x01000 -- 4096 B (64 × 64 B)
private def arExtCols         : Nat := 0x02000 -- 7 × 0x1000 = 0x7000 (stride 4096 B = 512 × 8 B)
private def arLde0            : Nat := 0x10000 -- 7 × 0x8000 = 0x38000 (stride 32768 B = 4096 × 8 B)
private def arR0Payloads      : Nat := 0x48000 -- 1024 × 224 B = 0x38000
private def arR0Salts         : Nat := 0x80000 -- 1024 × 64 B  = 0x10000
private def arTree0           : Nat := 0x90000 -- 2048 × 64 B  = 0x20000
private def arPolyF           : Nat := 0xB0000 -- 512 × 40 B   = 0x5000
private def arPolyFNext       : Nat := 0xB6000 -- 512 × 40 B   = 0x5000
private def arPolyW           : Nat := 0xBC000 -- 512 × 40 B   = 0x5000
private def arPolyWNext       : Nat := 0xC2000 -- 512 × 40 B   = 0x5000
private def arLde1Coords      : Nat := 0xC8000 -- 5 × 0x4000   = 0x14000 (stride 16384 B = 2048 × 8 B)
private def arR1Payloads      : Nat := 0xDC000 -- 512 × 160 B  = 0x14000
private def arR1Salts         : Nat := 0xF0000 -- 512 × 64 B   = 0x8000
private def arTree1           : Nat := 0xF8000 -- 1024 × 64 B  = 0x10000
private def arOpenBuf0        : Nat := 0x110000 -- 16 KiB
private def arOpenBuf1        : Nat := 0x114000 -- 16 KiB
private def arOutFront        : Nat := 0x120000 -- 64 KiB (final two-cursor proof output!)

/-! ## Section 5: Complete Multi-Threaded x86-64 `cryptix-whir-prover` Machine Code

Global callee-saved invariants maintained throughout `cx_worker` and all subroutines:
- `rbp` = per-thread heap base (`rdi` from `ProverShell`)
- `r14` = `proverSharedArenaBase` (`0x0180_0000_0000`)
- `r15` = `rodataBase` (`0x0800_0000`)
-/

-- 5.1 Utilities: memcpy, memzero, bitRev
private def fnMemcpy : List AsmItem :=
  [ .label "fn_memcpy",
    xor32R .rcx .rcx,
    .label "fn_mc_loop",
    cmp64R .rcx .rdx, .jcc ccAE "fn_mc_done",
    ld8 .rax (mkAddr .rsi 0 (some .rcx) .one),
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1, .jmp "fn_mc_loop",
    .label "fn_mc_done", retI ]

private def fnMemzero : List AsmItem :=
  [ .label "fn_memzero",
    xor32R .rcx .rcx, xor32R .rax .rax,
    .label "fn_mz_loop",
    cmp64R .rcx .rsi, .jcc ccAE "fn_mz_done",
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1, .jmp "fn_mz_loop",
    .label "fn_mz_done", retI ]

private def fnBitRev : List AsmItem :=
  [ .label "fn_bitRev",
    xor32R .rax .rax, mov64R .rcx .rsi,
    .label "fn_br_loop",
    test64R .rcx .rcx, .jcc ccE "fn_br_done",
    shl64I .rax 1, mov64R .rdx .rdi, and64I .rdx 1, or64R .rax .rdx,
    shr64I .rdi 1, sub64I .rcx 1, .jmp "fn_br_loop",
    .label "fn_br_done", retI ]

-- 5.2 Goldilocks arithmetic (canonical `< p`)
private def fnGlAdd : List AsmItem :=
  [ .label "fn_glAdd",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    sub64R .rdx .rsi,
    cmp64R .rdi .rdx, .jcc ccAE "fn_glAdd_sub",
    mov64R .rax .rdi, add64R .rax .rsi, retI,
    .label "fn_glAdd_sub",
    mov64R .rax .rdi, sub64R .rax .rdx, retI ]

private def fnGlSub : List AsmItem :=
  [ .label "fn_glSub",
    mov64R .rax .rdi,
    cmp64R .rdi .rsi, .jcc ccAE "fn_glSub_ge",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    sub64R .rdx .rsi, add64R .rax .rdx, retI,
    .label "fn_glSub_ge",
    sub64R .rax .rsi, retI ]

private def fnGlMul : List AsmItem :=
  [ .label "fn_glMul",
    mov64R .rax .rdi, mul64R .rsi,
    mov64R .rcx .rdx, shr64I .rcx 32,
    mov32R .r8 .rdx, mov32I .r9 0xFFFFFFFF,
    sub64R .rax .rcx, .jcc ccAE "fn_glMul_nb",
    sub64R .rax .r9,
    .label "fn_glMul_nb",
    imul64R .r8 .r9, add64R .rax .r8, .jcc ccAE "fn_glMul_nc",
    add64R .rax .r9,
    .label "fn_glMul_nc",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    cmp64R .rax .rdx, .jcc ccB "fn_glMul_done",
    sub64R .rax .rdx,
    .label "fn_glMul_done", retI ]

-- fn_glPow(rdi = base, rsi = exp) -> rax = base^exp mod p
private def fnGlPow : List AsmItem :=
  [ .label "fn_glPow",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64I .r13 1,
    .label "fn_glp_loop",
    test64R .r12 .r12, .jcc ccE "fn_glp_done",
    mov64R .rax .r12, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_glp_sq",
    mov64R .rdi .r13, mov64R .rsi .rbx, .call "fn_glMul", mov64R .r13 .rax,
    .label "fn_glp_sq",
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul", mov64R .rbx .rax,
    shr64I .r12 1, .jmp "fn_glp_loop",
    .label "fn_glp_done",
    mov64R .rax .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnGlSqPow : List AsmItem :=
  [ .label "fn_glSqPow",
    pushR .rbx, pushR .r12, mov64R .rbx .rdi, mov64R .r12 .rsi,
    .label "fn_glSq_loop",
    test64R .r12 .r12, .jcc ccE "fn_glSq_done",
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul", mov64R .rbx .rax,
    sub64I .r12 1, .jmp "fn_glSq_loop",
    .label "fn_glSq_done",
    mov64R .rax .rbx, popR .r12, popR .rbx, retI ]

private def fnGlInv : List AsmItem :=
  [ .label "fn_glInv",
    pushR .rbx, pushR .r12, pushR .r13, mov64R .rbx .rdi,
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64I .rsi 3, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .r13 .rax,
    mov64R .rdi .r13, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64I .rsi 12, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .rdi .rax, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r13 .rax,
    mov64R .rdi .r12, mov64I .rsi 33, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.3 Fp5 arithmetic (`X^5 - 3`, 40 B per element, aliasing-safe)
private def fnExt5Add : List AsmItem :=
  [ .label "fn_ext5Add",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5a_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5a_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    ld64 .rsi (mkAddr .r12 0 (some .r13) .eight),
    .call "fn_glAdd",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1, .jmp "fn_e5a_loop",
    .label "fn_e5a_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

private def fnExt5Sub : List AsmItem :=
  [ .label "fn_ext5Sub",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5s_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5s_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    ld64 .rsi (mkAddr .r12 0 (some .r13) .eight),
    .call "fn_glSub",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1, .jmp "fn_e5s_loop",
    .label "fn_e5s_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

private def fnExt5ScaleBase : List AsmItem :=
  [ .label "fn_ext5ScaleBase",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5sb_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5sb_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    mov64R .rsi .r12,
    .call "fn_glMul",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1, .jmp "fn_e5sb_loop",
    .label "fn_e5sb_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

private def fnExt5Mul : List AsmItem :=
  [ .label "fn_ext5Mul",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 40) .rdi, st64 (mkAddr .rsp 48) .rsi, st64 (mkAddr .rsp 56) .rdx,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 0) .rax, st64 (mkAddr .rsp 8) .rax,
    st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 24) .rax, st64 (mkAddr .rsp 32) .rax,
    xor32R .rbx .rbx,
    .label "fn_e5m_i",
    cmp64I .rbx 5, .jcc ccAE "fn_e5m_copy",
    xor32R .r12 .r12,
    .label "fn_e5m_j",
    cmp64I .r12 5, .jcc ccAE "fn_e5m_inext",
    ld64 .rax (mkAddr .rsp 48), ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rcx (mkAddr .rsp 56), ld64 .rsi (mkAddr .rcx 0 (some .r12) .eight),
    .call "fn_glMul",
    mov64R .r13 .rbx, add64R .r13 .r12,
    cmp64I .r13 5, .jcc ccB "fn_e5m_add",
    sub64I .r13 5, mov64R .rdi .rax, mov64I .rsi 3, .call "fn_glMul",
    .label "fn_e5m_add",
    ld64 .rdi (mkAddr .rsp 0 (some .r13) .eight), mov64R .rsi .rax, .call "fn_glAdd",
    st64 (mkAddr .rsp 0 (some .r13) .eight) .rax,
    add64I .r12 1, .jmp "fn_e5m_j",
    .label "fn_e5m_inext",
    add64I .rbx 1, .jmp "fn_e5m_i",
    .label "fn_e5m_copy",
    ld64 .rcx (mkAddr .rsp 40),
    ld64 .rax (mkAddr .rsp 0),  st64 (mkAddr .rcx 0)  .rax,
    ld64 .rax (mkAddr .rsp 8),  st64 (mkAddr .rcx 8)  .rax,
    ld64 .rax (mkAddr .rsp 16), st64 (mkAddr .rcx 16) .rax,
    ld64 .rax (mkAddr .rsp 24), st64 (mkAddr .rcx 24) .rax,
    ld64 .rax (mkAddr .rsp 32), st64 (mkAddr .rcx 32) .rax,
    add64I .rsp 64,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5OneMinus(rdi = outPtr, rsi = xPtr): out = 1 - x (aliasing-safe)
private def fnExt5OneMinus : List AsmItem :=
  [ .label "fn_ext5OneMinus",
    sub64I .rsp 48,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 8) .rax, st64 (mkAddr .rsp 16) .rax,
    st64 (mkAddr .rsp 24) .rax, st64 (mkAddr .rsp 32) .rax,
    mov64I .rax 1, st64 (mkAddr .rsp 0) .rax,
    mov64R .rdx .rsi, lea64 .rsi (mkAddr .rsp 0),
    .call "fn_ext5Sub",
    add64I .rsp 48, retI ]

-- fn_hornerExt5(rdi = outPtr, rsi = coeffsPtr, rdx = len, rcx = zPtr)
private def fnHornerExt5 : List AsmItem :=
  [ .label "fn_hornerExt5",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 32,
    st64 (mkAddr .rsp 0)  .rdi,
    st64 (mkAddr .rsp 8)  .rsi,
    st64 (mkAddr .rsp 16) .rcx,
    mov64R .rbx .rdx,
    mov64I .rsi 40, .call "fn_memzero",
    .label "fn_he5_loop",
    test64R .rbx .rbx, .jcc ccE "fn_he5_done",
    sub64I .rbx 1,
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 16),
    .call "fn_ext5Mul",
    imul64I .rdx .rbx 40, ld64 .rax (mkAddr .rsp 8), add64R .rdx .rax,
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi,
    .call "fn_ext5Add",
    .jmp "fn_he5_loop",
    .label "fn_he5_done",
    add64I .rsp 32,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_addPowWeightTable(rdi = wPtr, rsi = len, rdx = coeffPtr, rcx = zPtr)
-- w[i] += coeff * z^i for i = 0..len-1
private def fnAddPowWeightTable : List AsmItem :=
  [ .label "fn_addPowWeightTable",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 80,
    -- [rsp+0..40) = cur, [rsp+40] = wPtr, [rsp+48] = len, [rsp+56] = zPtr
    st64 (mkAddr .rsp 40) .rdi,
    st64 (mkAddr .rsp 48) .rsi,
    st64 (mkAddr .rsp 56) .rcx,
    lea64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdx, mov64I .rdx 40, .call "fn_memcpy",
    xor32R .rbx .rbx,
    .label "fn_apw_loop",
    ld64 .rax (mkAddr .rsp 48),
    cmp64R .rbx .rax, .jcc ccAE "fn_apw_done",
    imul64I .rdi .rbx 40, ld64 .rax (mkAddr .rsp 40), add64R .rdi .rax,
    mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 0),
    .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 56),
    .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "fn_apw_loop",
    .label "fn_apw_done",
    add64I .rsp 80,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.4 BLAKE2b-512 helpers (100% routed through verified `blake2b512_compress_8way_zmm`!)
private def fnB2FillVHiAll8 : List AsmItem :=
  [ .label "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2fv_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2fv_done",
    ld64 .rax (mkAddr .r15 roB2IvOff (some .rcx) .eight),
    cmp64I .rcx 4, .jcc ccNE "fn_b2fv_c6",
    xor64R .rax .rdi, .jmp "fn_b2fv_st",
    .label "fn_b2fv_c6",
    cmp64I .rcx 6, .jcc ccNE "fn_b2fv_st",
    test64R .rsi .rsi, .jcc ccE "fn_b2fv_st",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 16)), xor64R .rax .rdx,
    .label "fn_b2fv_st",
    mov64R .r8 .rcx, add64I .r8 8, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2fv_lane",
    cmp64I .r10 8, .jcc ccAE "fn_b2fv_wnext",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_b2fv_lane",
    .label "fn_b2fv_wnext",
    add64I .rcx 1, .jmp "fn_b2fv_w",
    .label "fn_b2fv_done", retI ]

private def fnB2SplatHAll8 : List AsmItem :=
  [ .label "fn_b2SplatHAll8",
    xor32R .rcx .rcx,
    .label "fn_b2sh_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2sh_done",
    ld64 .rax (mkAddr .rdi 0 (some .rcx) .eight),
    mov64R .r8 .rcx, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2sh_l",
    cmp64I .r10 8, .jcc ccAE "fn_b2sh_wn",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_b2sh_l",
    .label "fn_b2sh_wn",
    add64I .rcx 1, .jmp "fn_b2sh_w",
    .label "fn_b2sh_done", retI ]

private def fnB2bCompress1 : List AsmItem :=
  [ .label "fn_b2bCompress1",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .r8,
    pushR .rdx, pushR .rcx,
    .call "fn_b2SplatHAll8",
    popR .rsi, popR .rdi,
    .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2c1_m",
    cmp64I .rcx 16, .jcc ccAE "fn_b2c1_call",
    ld64 .rax (mkAddr .rbx 0 (some .rcx) .eight),
    mov64R .r8 .rcx, shl64I .r8 6,
    st64 (mkAddr .rbp regB2M (some .r8) .one) .rax,
    add64I .rcx 1, .jmp "fn_b2c1_m",
    .label "fn_b2c1_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_b2c1_out",
    cmp64I .rcx 8, .jcc ccAE "fn_b2c1_done",
    mov64R .r8 .rcx, shl64I .r8 6,
    ld64 .rax (mkAddr .rbp regB2H (some .r8) .one),
    st64 (mkAddr .r12 0 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_b2c1_out",
    .label "fn_b2c1_done",
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2bHashBytes : List AsmItem :=
  [ .label "fn_b2bHashBytes",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0) .rsi, st64 (mkAddr .rsp 8) .rdx, st64 (mkAddr .rsp 16) .rcx,
    mov64R .rsi .rdi, mov64R .rdi .rcx, mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 8), test64R .rax .rax, .jcc ccNE "fn_b2hb_nz",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    xor32R .rdx .rdx, mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .jmp "fn_b2hb_done",
    .label "fn_b2hb_nz",
    xor32R .rbx .rbx,
    .label "fn_b2hb_loop",
    ld64 .r12 (mkAddr .rsp 8), mov64R .r13 .r12, sub64R .r13 .rbx,
    cmp64I .r13 128, .jcc ccBE "fn_b2hb_last",
    lea64 .rdi (mkAddr .rbp regB2Blk), ld64 .rsi (mkAddr .rsp 0), add64R .rsi .rbx,
    mov64I .rdx 128, .call "fn_memcpy",
    add64I .rbx 128,
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64R .rdx .rbx, xor32R .rcx .rcx, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .jmp "fn_b2hb_loop",
    .label "fn_b2hb_last",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), ld64 .rsi (mkAddr .rsp 0), add64R .rsi .rbx,
    mov64R .rdx .r13, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    ld64 .rdx (mkAddr .rsp 8), mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .label "fn_b2hb_done",
    add64I .rsp 48, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2bCompressPairs8Way : List AsmItem :=
  [ .label "fn_b2bCompressPairs8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, mov64R .r13 .rcx,
    .call "fn_b2SplatHAll8",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2p8_l",
    cmp64I .rcx 8, .jcc ccAE "fn_b2p8_call",
    mov64R .rdi .rcx, cmp64R .rdi .r13, .jcc ccB "fn_b2p8_inb",
    xor32R .rdi .rdi,
    .label "fn_b2p8_inb",
    shl64I .rdi 7, add64R .rdi .rbx,
    xor32R .r8 .r8,
    .label "fn_b2p8_w",
    cmp64I .r8 16, .jcc ccAE "fn_b2p8_ln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2p8_w",
    .label "fn_b2p8_ln",
    add64I .rcx 1, .jmp "fn_b2p8_l",
    .label "fn_b2p8_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_b2p8_ul",
    cmp64R .rcx .r13, .jcc ccAE "fn_b2p8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_b2p8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_b2p8_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2p8_uw",
    .label "fn_b2p8_uln",
    add64I .rcx 1, .jmp "fn_b2p8_ul",
    .label "fn_b2p8_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_deriveLeafSalts8Way(rdi = saltH1_ptr, rsi = numLeaves, rdx = startLeaf, rcx = dst8Salts_ptr)
private def fnDeriveLeafSalts8Way : List AsmItem :=
  [ .label "fn_deriveLeafSalts8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, mov64R .r13 .rcx,
    .call "fn_b2SplatHAll8",
    mov64I .rdi 144, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    xor32R .rcx .rcx,
    .label "fn_dls_l",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_call",
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rbx,
    mov64R .rax .r12, add64R .rax .rcx,
    st64 (mkAddr .rbp (regB2M + 64) (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_dls_l",
    .label "fn_dls_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_dls_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r13,
    xor32R .r8 .r8,
    .label "fn_dls_uw",
    cmp64I .r8 8, .jcc ccAE "fn_dls_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_dls_uw",
    .label "fn_dls_uln",
    add64I .rcx 1, .jmp "fn_dls_ul",
    .label "fn_dls_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- Generalized 1..3-block 8-way leaf hasher (handles 64 B, 160 B, 224 B, and 288 B leaves via `blake2b512_compress_8way_zmm`!)
-- fn_b2bHashFixedLen8Way(rdi = initH_ptr, rsi = rowsBase_ptr, rdx = rowByteLen,
--                        rcx = saltsPtr_or_0, r8 = dst8Digests_ptr)
-- Stages 8 payloads into `rbp + regLeafBuf8 + lane * 384` (up to 384 B = 3 blocks)!
private def fnB2bHashFixedLen8Way : List AsmItem :=
  -- stack: [rsp+0]=initH, [rsp+8]=rowsBase, [rsp+16]=rowByteLen, [rsp+24]=saltsPtr,
  --        [rsp+32]=dstPtr, [rsp+40]=totalLen, [rsp+48]=blkOff
  [ .label "fn_b2bHashFixedLen8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    st64 (mkAddr .rsp 16) .rdx, st64 (mkAddr .rsp 24) .rcx, st64 (mkAddr .rsp 32) .r8,
    mov64R .rax .rdx,
    test64R .rcx .rcx, .jcc ccE "fn_hf8_ns",
    add64I .rax 64,
    .label "fn_hf8_ns",
    st64 (mkAddr .rsp 40) .rax,     -- totalLen ∈ {64, 160, 224, 288}
    lea64 .rdi (mkAddr .rbp regLeafBuf8), mov64I .rsi 3072, .call "fn_memzero",
    xor32R .rbx .rbx,               -- lane = 0..7
    .label "fn_hf8_st",
    cmp64I .rbx 8, .jcc ccAE "fn_hf8_init",
    imul64I .rdi .rbx 384, lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    ld64 .rdx (mkAddr .rsp 16),
    mov64R .rsi .rbx, imul64R .rsi .rdx, ld64 .rax (mkAddr .rsp 8), add64R .rsi .rax,
    .call "fn_memcpy",
    ld64 .rcx (mkAddr .rsp 24), test64R .rcx .rcx, .jcc ccE "fn_hf8_stn",
    imul64I .rdi .rbx 384, ld64 .rax (mkAddr .rsp 16), add64R .rdi .rax,
    lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    mov64R .rsi .rbx, shl64I .rsi 6, add64R .rsi .rcx,
    mov64I .rdx 64, .call "fn_memcpy",
    .label "fn_hf8_stn",
    add64I .rbx 1, .jmp "fn_hf8_st",
    -- Splat initial H into regB2V[0..7], then loop over 128 B blocks!
    .label "fn_hf8_init",
    ld64 .rdi (mkAddr .rsp 0), .call "fn_b2SplatHAll8",
    xor32R .rax .rax, st64 (mkAddr .rsp 48) .rax, -- blkOff = 0
    .label "fn_hf8_blk",
    ld64 .rbx (mkAddr .rsp 48),     -- blkOff
    ld64 .r12 (mkAddr .rsp 40),     -- totalLen
    mov64R .r13 .rbx, add64I .r13 128, -- blkOff + 128
    cmp64R .r13 .r12,
    .jcc ccAE "fn_hf8_last",
    -- Non-final block: tLo = blkOff + 128, isLast = 0
    mov64R .rdi .r13, xor32R .rsi .rsi, .call "fn_b2FillVHiAll8",
    .jmp "fn_hf8_xpose",
    .label "fn_hf8_last",
    mov64R .rdi .r12, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    .label "fn_hf8_xpose",
    xor32R .rcx .rcx,               -- lane = 0..7
    .label "fn_hf8_xl",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_comp",
    imul64I .rdi .rcx 384, add64R .rdi .rbx,
    lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_hf8_xw",
    cmp64I .r8 16, .jcc ccAE "fn_hf8_xln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_xw",
    .label "fn_hf8_xln",
    add64I .rcx 1, .jmp "fn_hf8_xl",
    .label "fn_hf8_comp",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    cmp64R .r13 .r12, .jcc ccAE "fn_hf8_unpack",
    -- Advance to next block: copy regB2H (512 B) -> regB2V[0..7], blkOff += 128
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2H), mov64I .rdx 512, .call "fn_memcpy",
    st64 (mkAddr .rsp 48) .r13,
    .jmp "fn_hf8_blk",
    .label "fn_hf8_unpack",
    ld64 .r12 (mkAddr .rsp 32),
    xor32R .rcx .rcx,
    .label "fn_hf8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_hf8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_hf8_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_uw",
    .label "fn_hf8_uln",
    add64I .rcx 1, .jmp "fn_hf8_ul",
    .label "fn_hf8_done",
    add64I .rsp 64, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.5 Per-Thread `ZookMsb` Sub-Seed & CSPRNG (zero shared mutable state — safe in parallel Phase 1!)
-- fn_deriveSubSeed(rdi = tag, rsi = idx, rdx = out32Ptr)
private def fnDeriveSubSeed : List AsmItem :=
  [ .label "fn_deriveSubSeed",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    st64 (mkAddr .rbp regB2Blk) .rbx,
    st64 (mkAddr .rbp (regB2Blk + 8)) .r12,
    lea64 .rdi (mkAddr .r14 arSeedMixH1), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 144, mov64I .rcx 1, lea64 .r8 (mkAddr .rbp regCsprngOut),
    .call "fn_b2bCompress1",
    mov64R .rdi .r13, lea64 .rsi (mkAddr .rbp regCsprngOut), mov64I .rdx 32, .call "fn_memcpy",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_csprngFillBase(rdi = seed32Ptr, rsi = dstU64Ptr, rdx = count <= 4096)
-- Exact match to `Cryptix.CertiWHIR.Prover.csprngBaseVec` (chunk 0, `< p` rejection sampling)!
private def fnCsprngFillBase : List AsmItem :=
  [ .label "fn_csprngFillBase",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 32,
    st64 (mkAddr .rsp 0) .rsi,      -- dstPtr
    st64 (mkAddr .rsp 8) .rdx,      -- count
    -- Precompute keyed CSPRNG h1 in rbp + regCsprngH1
    pushR .rdi,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    popR .rsi,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2CsprngInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .rbp regCsprngH1),
    .call "fn_b2bCompress1",
    xor32R .rbx .rbx,               -- emitted = 0
    xor32R .r12 .r12,               -- ctr = 0
    .label "fn_cf_blk",
    ld64 .rax (mkAddr .rsp 8),
    cmp64R .rbx .rax, .jcc ccAE "fn_cf_done",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    -- chunkIdx = 0 at +0, ctr at +8
    st64 (mkAddr .rbp (regB2Blk + 8)) .r12,
    add64I .r12 1,
    lea64 .rdi (mkAddr .rbp regCsprngH1), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 144, mov64I .rcx 1, lea64 .r8 (mkAddr .rbp regCsprngOut),
    .call "fn_b2bCompress1",
    xor32R .r13 .r13,               -- w = 0..7
    .label "fn_cf_w",
    cmp64I .r13 8, .jcc ccAE "fn_cf_blk",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_cf_done",
    ld64 .rcx (mkAddr .rbp regCsprngOut (some .r13) .eight),
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), -- p
    cmp64R .rcx .rdx, .jcc ccAE "fn_cf_wn",
    ld64 .rdi (mkAddr .rsp 0),
    st64 (mkAddr .rdi 0 (some .rbx) .eight) .rcx,
    add64I .rbx 1,
    .label "fn_cf_wn",
    add64I .r13 1, .jmp "fn_cf_w",
    .label "fn_cf_done",
    add64I .rsp 32, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.6 WHIR `V7Challenger` & 8-Way AVX-512 Single-Block WHIR PoW Grinder
private def fnChalObserve : List AsmItem :=
  [ .label "fn_chalObserve",
    pushR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen),
    mov64R .rdx .rsi, mov64R .rsi .rdi,
    lea64 .rdi (mkAddr .r14 arChalPending (some .rcx) .one),
    .call "fn_memcpy",
    popR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen), add64R .rcx .rsi,
    st64 (mkAddr .r14 arChalPendLen) .rcx,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    retI ]

-- fn_chalObserveTagged(rdi = domInitH_ptr, rsi = payloadPtr, rdx = payloadLen)
private def fnChalObserveTagged : List AsmItem :=
  [ .label "fn_chalObserveTagged",
    lea64 .rcx (mkAddr .rbp regTmp2),
    .call "fn_b2bHashBytes",
    lea64 .rdi (mkAddr .rbp regTmp2), mov64I .rsi 64,
    .call "fn_chalObserve",
    retI ]

private def fnChalFlush : List AsmItem :=
  [ .label "fn_chalFlush",
    ld64 .rax (mkAddr .r14 arChalPendLen), test64R .rax .rax, .jcc ccE "fn_cf_end",
    ld64 .rcx (mkAddr .r14 arChalRound), add64I .rcx 1, st64 (mkAddr .r14 arChalRound) .rcx,
    st64 (mkAddr .rbp regB2Msg) .rcx,
    lea64 .rdi (mkAddr .rbp (regB2Msg + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen),
    lea64 .rdi (mkAddr .rbp (regB2Msg + 72)), lea64 .rsi (mkAddr .r14 arChalPending), .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen), add64I .rdx 72,
    lea64 .rdi (mkAddr .r15 roB2WhirAbsOff), lea64 .rsi (mkAddr .rbp regB2Msg),
    lea64 .rcx (mkAddr .r14 arChalState), .call "fn_b2bHashBytes",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalPendLen) .rax, st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    .label "fn_cf_end", retI ]

private def fnChalSampleU64 : List AsmItem :=
  [ .label "fn_chalSampleU64",
    .call "fn_chalFlush",
    ld64 .rcx (mkAddr .r14 arChalOutPos), cmp64I .rcx 8, .jcc ccB "fn_cs_take",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rax (mkAddr .r14 arChalRound), st64 (mkAddr .rbp regB2Blk) .rax,
    lea64 .rdi (mkAddr .rbp (regB2Blk + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arChalSqzCtr), st64 (mkAddr .rbp (regB2Blk + 72)) .rax,
    add64I .rax 1, st64 (mkAddr .r14 arChalSqzCtr) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSqzOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 80, mov64I .rcx 1, lea64 .r8 (mkAddr .r14 arChalOutWords), .call "fn_b2bCompress1",
    xor32R .rcx .rcx,
    .label "fn_cs_take",
    ld64 .rax (mkAddr .r14 arChalOutWords (some .rcx) .eight),
    add64I .rcx 1, st64 (mkAddr .r14 arChalOutPos) .rcx,
    retI ]

private def fnChalSampleExt5 : List AsmItem :=
  [ .label "fn_chalSampleExt5",
    pushR .rbx, pushR .r12, mov64R .rbx .rdi, xor32R .r12 .r12,
    .label "fn_cse_c",
    cmp64I .r12 5, .jcc ccAE "fn_cse_done",
    .label "fn_cse_rej",
    .call "fn_chalSampleU64",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), cmp64R .rax .rdx, .jcc ccAE "fn_cse_rej",
    st64 (mkAddr .rbx 0 (some .r12) .eight) .rax,
    add64I .r12 1, .jmp "fn_cse_c",
    .label "fn_cse_done",
    popR .r12, popR .rbx, retI ]

-- fn_whirGrindPow8Way(rdi = qpowBits) -> rax = exact smallest winning nonce (observes winning digest into ch!)
-- Runs 8 single-block BLAKE2b-512(.whirPow, nonce_le || chFlushed.state) per call via `blake2b512_compress_8way_zmm`!
private def fnWhirGrindPow8Way : List AsmItem :=
  [ .label "fn_whirGrindPow8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64I .r12 1, mov64R .rcx .rdi, shl64CL .r12, sub64I .r12 1, -- r12 = mask
    .call "fn_chalFlush",
    -- Pre-fill m[1..8] with splatted ch.state[0..7] and m[9..15] = 0
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    xor32R .rcx .rcx,
    .label "fn_wgp_sm",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_go",
    ld64 .rax (mkAddr .r14 arChalState (some .rcx) .eight),
    mov64R .r8 .rcx, add64I .r8 1, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2M (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_wgp_sml",
    cmp64I .r10 8, .jcc ccAE "fn_wgp_smn",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_wgp_sml",
    .label "fn_wgp_smn",
    add64I .rcx 1, .jmp "fn_wgp_sm",
    .label "fn_wgp_go",
    xor32R .rbx .rbx,               -- baseNonce = 0
    .label "fn_wgp_search",
    lea64 .rdi (mkAddr .r15 roB2WhirPowOff), .call "fn_b2SplatHAll8",
    mov64I .rdi 72, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_wgp_m0",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_call",
    mov64R .rax .rbx, add64R .rax .rcx,
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_wgp_m0",
    .label "fn_wgp_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_wgp_scan",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_next",
    ld64 .rax (mkAddr .rbp regB2H (some .rcx) .eight),
    and64R .rax .r12, test64R .rax .rax, .jcc ccE "fn_wgp_hit",
    add64I .rcx 1, .jmp "fn_wgp_scan",
    .label "fn_wgp_next",
    add64I .rbx 8, .jmp "fn_wgp_search",
    .label "fn_wgp_hit",
    mov64R .r13 .rbx, add64R .r13 .rcx, -- winning nonce
    -- Unpack winning digest from lane rcx into regTmp2 (64 B) and observe into ch!
    xor32R .r8 .r8,
    .label "fn_wgp_ud",
    cmp64I .r8 8, .jcc ccAE "fn_wgp_obs",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rbp regTmp2 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_wgp_ud",
    .label "fn_wgp_obs",
    lea64 .rdi (mkAddr .rbp regTmp2), mov64I .rsi 64, .call "fn_chalObserve",
    mov64R .rax .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.7 Goldilocks Radix-2 DIT NTT Calling `goldilocks_butterfly_8way_zmm` Verbatim!
private def fnBitRevPermute : List AsmItem :=
  [ .label "fn_bitRevPermute",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi,
    mov64I .r13 1, mov64R .rcx .rsi, shl64CL .r13,
    xor32R .r8 .r8,
    .label "fn_brp_loop",
    cmp64R .r8 .r13, .jcc ccAE "fn_brp_done",
    pushR .r8, mov64R .rdi .r8, mov64R .rsi .r12, .call "fn_bitRev", popR .r8,
    cmp64R .r8 .rax, .jcc ccAE "fn_brp_next",
    ld64 .rcx (mkAddr .rbx 0 (some .r8) .eight),
    ld64 .rdx (mkAddr .rbx 0 (some .rax) .eight),
    st64 (mkAddr .rbx 0 (some .r8) .eight) .rdx,
    st64 (mkAddr .rbx 0 (some .rax) .eight) .rcx,
    .label "fn_brp_next",
    add64I .r8 1, .jmp "fn_brp_loop",
    .label "fn_brp_done",
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnNttDitCore : List AsmItem :=
  [ .label "fn_nttDitCore",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi, st64 (mkAddr .rsp 16) .rdx,
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax, st64 (mkAddr .rsp 40) .rax,
    xor32R .rax .rax, st64 (mkAddr .rsp 24) .rax,
    .label "fn_ntt_stage",
    ld64 .rcx (mkAddr .rsp 24), ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_ntt_done",
    mov64I .rax 1, shl64CL .rax, st64 (mkAddr .rsp 32) .rax,
    mov64R .rdx .rax, sub64I .rdx 1, shl64I .rdx 3,
    ld64 .rsi (mkAddr .rsp 16), add64R .rdx .rsi, st64 (mkAddr .rsp 48) .rdx,
    xor32R .rbx .rbx,
    .label "fn_ntt_blk",
    ld64 .rax (mkAddr .rsp 40), cmp64R .rbx .rax, .jcc ccAE "fn_ntt_snext",
    ld64 .r12 (mkAddr .rsp 32), cmp64I .r12 8, .jcc ccAE "fn_ntt_8way",
    xor32R .r13 .r13,
    .label "fn_ntt_sc",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0),
    mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12,
    ld64 .rdi (mkAddr .rax 0 (some .rcx) .eight),
    ld64 .rdx (mkAddr .rsp 48), ld64 .rsi (mkAddr .rdx 0 (some .r13) .eight),
    .call "fn_glMul",
    pushR .rax,
    ld64 .rdx (mkAddr .rsp 8), mov64R .rcx .rbx, add64R .rcx .r13,
    ld64 .rdi (mkAddr .rdx 0 (some .rcx) .eight),
    pushR .rdi, mov64R .rsi .rax, .call "fn_glAdd",
    ld64 .rdx (mkAddr .rsp 16), mov64R .rcx .rbx, add64R .rcx .r13,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    popR .rdi, popR .rsi, .call "fn_glSub",
    ld64 .rdx (mkAddr .rsp 0), mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    add64I .r13 1, .jmp "fn_ntt_sc",
    .label "fn_ntt_8way",
    xor32R .r13 .r13,
    .label "fn_ntt_8l",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0), mov64R .rcx .rbx, add64R .rcx .r13,
    lea64 .rdi (mkAddr .rax 0 (some .rcx) .eight),
    add64R .rcx .r12, lea64 .rsi (mkAddr .rax 0 (some .rcx) .eight),
    ld64 .rax (mkAddr .rsp 48), lea64 .rdx (mkAddr .rax 0 (some .r13) .eight),
    lea64 .rcx (mkAddr .r15 roGlConstsOff),
    .call "goldilocks_butterfly_8way_zmm",
    add64I .r13 8, .jmp "fn_ntt_8l",
    .label "fn_ntt_bnext",
    add64R .rbx .r12, add64R .rbx .r12, .jmp "fn_ntt_blk",
    .label "fn_ntt_snext",
    ld64 .rax (mkAddr .rsp 24), add64I .rax 1, st64 (mkAddr .rsp 24) .rax,
    .jmp "fn_ntt_stage",
    .label "fn_ntt_done",
    add64I .rsp 64, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.8 Persistent Sense-Reversing `futex` Barrier & Parallel 8-Way Merkle Internal Tree Build
private def fnBarrierWait : List AsmItem :=
  [ .label "fn_barrierWait",
    mov64I .r8 barrierPhaseSeqAddr, mov64I .r9 barrierArrivedAddr,
    mov32I .rax 1,
    .raw [0xF0, 0x41, 0x0F, 0xC1, 0x01], -- lock xadd dword [r9], eax
    add64I .rax 1, cmp32R .rax .rdi, .jcc ccNE "fn_bar_wait",
    xor32R .rcx .rcx, st32 (mkAddr .r9 0) .rcx,
    .raw [0xF0, 0x41, 0xFF, 0x00],       -- lock inc dword [r8]
    mov64R .rdi .r8, mov32I .rsi (UInt32.ofNat futexWakePrivate),
    mov32I .rdx (UInt32.ofNat futexWakeAll),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex), syscallI, retI,
    .label "fn_bar_wait",
    ld32 .rax (mkAddr .r8 0), cmp32R .rax .rsi, .jcc ccNE "fn_bar_done",
    pushR .rdi, pushR .rsi,
    mov64R .rdi .r8, mov32R .rdx .rsi,
    mov32I .rsi (UInt32.ofNat futexWaitPrivate),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex), syscallI,
    popR .rsi, popR .rdi, mov64I .r8 barrierPhaseSeqAddr,
    .jmp "fn_bar_wait",
    .label "fn_bar_done", retI ]

private def fnNextBarrier : List AsmItem :=
  [ .label "fn_nextBarrier",
    ld64 .rdi (mkAddr .rbp regNThreads),
    ld64 .rsi (mkAddr .rbp regBarrierGen),
    mov64R .rax .rsi, add64I .rax 1, st64 (mkAddr .rbp regBarrierGen) .rax,
    .call "fn_barrierWait", retI ]

private def fnBuildMerkleInternalPar : List AsmItem :=
  [ .label "fn_buildMerkleInternalPar",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    xor32R .rax .rax, st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 32) .rax,
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax, st64 (mkAddr .rsp 24) .rax,
    .label "fn_bmi_lv",
    ld64 .rcx (mkAddr .rsp 32), ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_bmi_done",
    ld64 .r12 (mkAddr .rsp 24), mov64R .r13 .r12, shr64I .r13 1,
    ld64 .rbx (mkAddr .rsp 16), mov64R .rax .r12, shl64I .rax 6, add64R .rax .rbx,
    pushR .rax,
    cmp64I .r13 8, .jcc ccB "fn_bmi_small",
    mov64R .rax .r13, shr64I .rax 3, pushR .rax,
    ld64 .r12 (mkAddr .rbp regTid),
    .label "fn_bmi_gl",
    ld64 .rax (mkAddr .rsp 0), cmp64R .r12 .rax, .jcc ccAE "fn_bmi_gdone",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 16), add64R .rsi .rbx,
    mov64R .rax .r12, shl64I .rax 10, add64R .rsi .rax,
    ld64 .rdx (mkAddr .rsp 16), ld64 .rax (mkAddr .rsp 8), add64R .rdx .rax,
    mov64R .rax .r12, shl64I .rax 9, add64R .rdx .rax,
    mov64I .rcx 8, .call "fn_b2bCompressPairs8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .r12 .rax, .jmp "fn_bmi_gl",
    .label "fn_bmi_gdone",
    popR .rax, .jmp "fn_bmi_bar",
    .label "fn_bmi_small",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_bmi_bar",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 8), add64R .rsi .rbx,
    ld64 .rdx (mkAddr .rsp 8), ld64 .rax (mkAddr .rsp 0), add64R .rdx .rax,
    mov64R .rcx .r13, .call "fn_b2bCompressPairs8Way",
    .label "fn_bmi_bar",
    popR .rax, st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 24) .r13,
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rsp 32), add64I .rax 1, st64 (mkAddr .rsp 32) .rax,
    .jmp "fn_bmi_lv",
    .label "fn_bmi_done",
    ld64 .rax (mkAddr .rsp 16),
    add64I .rsp 48, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.9 WHIR Reverse-Back-Cursor Pruned Merkle Opening Serializer (exact `MerkleTree.openPruned`)
-- Precondition: caller copied `qCount` query indices into `arFrontierA[0..qCount-1]`,
-- stored `qCount` in `rbp + regOpenQCount` and `payloadBytes` in `rbp + regOpenPayBytes`.
-- Args: rdi = outBufPtr, rsi = treeBasePtr, rdx = payloadsBasePtr, rcx = saltsBasePtr_or_0, r8 = logLeaves
-- Returns: rax = total opening byte length written to `outBufPtr`.
private def fnEmitWhirOpening : List AsmItem :=
  -- stack: [rsp+0]=outBufBase, [rsp+8]=outCursor, [rsp+16]=treeBase, [rsp+24]=payloadsBase,
  --        [rsp+32]=saltsBase, [rsp+40]=logLeaves, [rsp+48]=uniqCount, [rsp+56]=frontLen, [rsp+64]=sibCount
  [ .label "fn_emitWhirOpening",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 80,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rdi,
    st64 (mkAddr .rsp 16) .rsi, st64 (mkAddr .rsp 24) .rdx,
    st64 (mkAddr .rsp 32) .rcx, st64 (mkAddr .rsp 40) .r8,
    -- 1. Insertion sort arFrontierA[0..qCount-1] ascending
    mov64I .rbx 1,
    .label "fn_ewo_si",
    ld64 .rax (mkAddr .rbp regOpenQCount), cmp64R .rbx .rax, .jcc ccAE "fn_ewo_dedup",
    ld64 .r12 (mkAddr .r14 arFrontierA (some .rbx) .eight),
    mov64R .r13 .rbx,
    .label "fn_ewo_sj",
    test64R .r13 .r13, .jcc ccE "fn_ewo_sput",
    mov64R .rcx .r13, sub64I .rcx 1,
    ld64 .rax (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .r12, .jcc ccBE "fn_ewo_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .rax,
    mov64R .r13 .rcx, .jmp "fn_ewo_sj",
    .label "fn_ewo_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .r12,
    add64I .rbx 1, .jmp "fn_ewo_si",
    -- 2. Deduplicate arFrontierA in place -> uniqCount; save copy in arUniqIdx
    .label "fn_ewo_dedup",
    mov64I .r12 1, mov64I .rbx 1,
    .label "fn_ewo_dl",
    ld64 .rax (mkAddr .rbp regOpenQCount), cmp64R .rbx .rax, .jcc ccAE "fn_ewo_ddone",
    ld64 .rax (mkAddr .r14 arFrontierA (some .rbx) .eight),
    mov64R .rcx .r12, sub64I .rcx 1,
    ld64 .rdx (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .rdx, .jcc ccE "fn_ewo_dn",
    st64 (mkAddr .r14 arFrontierA (some .r12) .eight) .rax,
    add64I .r12 1,
    .label "fn_ewo_dn",
    add64I .rbx 1, .jmp "fn_ewo_dl",
    .label "fn_ewo_ddone",
    st64 (mkAddr .rsp 48) .r12,     -- uniqCount
    st64 (mkAddr .rsp 56) .r12,     -- frontLen
    lea64 .rdi (mkAddr .r14 arUniqIdx), lea64 .rsi (mkAddr .r14 arFrontierA),
    mov64R .rdx .r12, shl64I .rdx 3, .call "fn_memcpy",
    -- 3. Collect all missing siblings bottom-up into arSibTmp[0..sibCount-1]
    xor32R .rax .rax, st64 (mkAddr .rsp 64) .rax, -- sibCount = 0
    xor32R .rbx .rbx,               -- layerOff = 0
    ld64 .rcx (mkAddr .rsp 40), mov64I .r12 1, shl64CL .r12, -- layerCnt = 2^logLeaves
    xor32R .r13 .r13,               -- lv = 0
    .label "fn_ewo_lv",
    ld64 .rax (mkAddr .rsp 40), cmp64R .r13 .rax, .jcc ccAE "fn_ewo_emitSibs",
    pushR .rbx, pushR .r12, pushR .r13, -- stack +24!
    xor32R .r8 .r8, xor32R .r9 .r9,
    .label "fn_ewo_wl",
    ld64 .rax (mkAddr .rsp 80),     -- frontLen (56 + 24)
    cmp64R .r8 .rax, .jcc ccAE "fn_ewo_wdone",
    ld64 .rcx (mkAddr .r14 arFrontierA (some .r8) .eight),
    mov64R .rdx .rcx, shr64I .rdx 1,
    st64 (mkAddr .r14 arFrontierB (some .r9) .eight) .rdx,
    add64I .r9 1,
    mov64R .rsi .r8, add64I .rsi 1, cmp64R .rsi .rax, .jcc ccAE "fn_ewo_csib",
    ld64 .rdi (mkAddr .r14 arFrontierA (some .rsi) .eight), shr64I .rdi 1,
    cmp64R .rdi .rdx, .jcc ccNE "fn_ewo_csib",
    add64I .r8 2, .jmp "fn_ewo_wl",
    .label "fn_ewo_csib",
    xor64I .rcx 1, shl64I .rcx 6,
    ld64 .rsi (mkAddr .rsp 40),     -- treeBase (16 + 24)
    ld64 .rax (mkAddr .rsp 16),     -- layerOff (saved rbx)
    add64R .rsi .rax, add64R .rsi .rcx,
    pushR .r8, pushR .r9,           -- stack +40!
    ld64 .rax (mkAddr .rsp 104),    -- sibCount (64 + 40)
    mov64R .rdi .rax, shl64I .rdi 6, lea64 .rdi (mkAddr .r14 arSibTmp (some .rdi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 104), add64I .rax 1, st64 (mkAddr .rsp 104) .rax,
    popR .r9, popR .r8,
    add64I .r8 1, .jmp "fn_ewo_wl",
    .label "fn_ewo_wdone",
    st64 (mkAddr .rsp 80) .r9,
    lea64 .rdi (mkAddr .r14 arFrontierA), lea64 .rsi (mkAddr .r14 arFrontierB),
    mov64R .rdx .r9, shl64I .rdx 3, .call "fn_memcpy",
    popR .r13, popR .r12, popR .rbx,
    mov64R .rax .r12, shl64I .rax 6, add64R .rbx .rax,
    shr64I .r12 1, add64I .r13 1, .jmp "fn_ewo_lv",
    -- 4. Emit siblings in REVERSE order: sibs[M-1] .. sibs[0]
    .label "fn_ewo_emitSibs",
    ld64 .rbx (mkAddr .rsp 64),     -- i = sibCount
    .label "fn_ewo_esl",
    test64R .rbx .rbx, .jcc ccE "fn_ewo_emitLeaves",
    sub64I .rbx 1,
    mov64R .rsi .rbx, shl64I .rsi 6, lea64 .rsi (mkAddr .r14 arSibTmp (some .rsi) .one),
    ld64 .rdi (mkAddr .rsp 8), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), add64I .rdi 64, st64 (mkAddr .rsp 8) .rdi,
    .jmp "fn_ewo_esl",
    -- 5. Emit unique leaves in DESCENDING order: payloadAt(idx) [|| salt(idx)]
    .label "fn_ewo_emitLeaves",
    ld64 .rbx (mkAddr .rsp 48),     -- k = uniqCount
    .label "fn_ewo_ell",
    test64R .rbx .rbx, .jcc ccE "fn_ewo_done",
    sub64I .rbx 1,
    ld64 .r12 (mkAddr .r14 arUniqIdx (some .rbx) .eight), -- leafIdx
    ld64 .rdx (mkAddr .rbp regOpenPayBytes),
    mov64R .rsi .r12, imul64R .rsi .rdx, ld64 .rax (mkAddr .rsp 24), add64R .rsi .rax,
    ld64 .rdi (mkAddr .rsp 8), .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), ld64 .rdx (mkAddr .rbp regOpenPayBytes), add64R .rdi .rdx,
    st64 (mkAddr .rsp 8) .rdi,
    ld64 .rax (mkAddr .rsp 32), test64R .rax .rax, .jcc ccE "fn_ewo_ell",
    mov64R .rsi .r12, shl64I .rsi 6, add64R .rsi .rax,
    ld64 .rdi (mkAddr .rsp 8), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), add64I .rdi 64, st64 (mkAddr .rsp 8) .rdi,
    .jmp "fn_ewo_ell",
    .label "fn_ewo_done",
    ld64 .rax (mkAddr .rsp 8), ld64 .rcx (mkAddr .rsp 0), sub64R .rax .rcx,
    add64I .rsp 80, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.10 Odd-Characteristic Coset Leaf Fold (`k = 2`, 4 lanes in `arLaneVals`)
-- fn_foldCosetLeaf4(rdi = xLeaf, rsi = alpha0Ptr, rdx = alpha1Ptr, rcx = outValPtr) -> rax = foldedPtBase
private def fnFoldCosetLeaf4 : List AsmItem :=
  -- stack: [rsp+0]=xLeaf, [rsp+8]=alpha0Ptr, [rsp+16]=alpha1Ptr, [rsp+24]=outValPtr,
  --        [rsp+32]=xLeaf2, [rsp+40..80)=omAlpha, [rsp+80..120)=f0, [rsp+120..160)=f1,
  --        [rsp+160..240)=midVals[0..1]
  [ .label "fn_foldCosetLeaf4",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 248,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    st64 (mkAddr .rsp 16) .rdx, st64 (mkAddr .rsp 24) .rcx,
    -- Step 0 (alpha0): pair 0 at p0 = xLeaf, pair 1 at p1 = xLeaf * ω_2
    lea64 .rdi (mkAddr .rsp 40), ld64 .rsi (mkAddr .rsp 8), .call "fn_ext5OneMinus",
    xor32R .rbx .rbx,               -- i = 0, 1
    .label "fn_fcl_s0",
    cmp64I .rbx 2, .jcc ccAE "fn_fcl_s1",
    -- p = (i == 0) ? xLeaf : xLeaf * ω_2
    ld64 .r12 (mkAddr .rsp 0),
    test64R .rbx .rbx, .jcc ccE "fn_fcl_p0",
    mov64R .rdi .r12, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 40)), .call "fn_glMul", mov64R .r12 .rax,
    .label "fn_fcl_p0",
    -- f0 = (v0 + v1) * invTwo
    imul64I .rsi .rbx 80, lea64 .rsi (mkAddr .r14 arLaneVals (some .rsi) .one),
    lea64 .rdx (mkAddr .rsi 40),
    lea64 .rdi (mkAddr .rsp 80), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, ld64 .rdx (mkAddr .r15 (roGlConstsOff + 24)),
    .call "fn_ext5ScaleBase",
    -- f1 = (v0 - v1) * (invTwo * p^-1)
    imul64I .rsi .rbx 80, lea64 .rsi (mkAddr .r14 arLaneVals (some .rsi) .one),
    lea64 .rdx (mkAddr .rsi 40),
    lea64 .rdi (mkAddr .rsp 120), .call "fn_ext5Sub",
    mov64R .rdi .r12, .call "fn_glInv",
    mov64R .rdi .rax, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_glMul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, mov64R .rdx .rax, .call "fn_ext5ScaleBase",
    -- midVals[i] = omAlpha * f0 + alpha0 * f1
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 40), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 8), .call "fn_ext5Mul",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .rsp 160 (some .rdi) .one),
    lea64 .rsi (mkAddr .rsp 80), lea64 .rdx (mkAddr .rsp 120), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "fn_fcl_s0",
    -- Step 1 (alpha1): pair (midVals[0], midVals[1]) at p = xLeaf^2; return foldedPt = xLeaf^4
    .label "fn_fcl_s1",
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, .call "fn_glMul",
    st64 (mkAddr .rsp 32) .rax,     -- xLeaf^2
    lea64 .rdi (mkAddr .rsp 40), ld64 .rsi (mkAddr .rsp 16), .call "fn_ext5OneMinus",
    lea64 .rdi (mkAddr .rsp 80), lea64 .rsi (mkAddr .rsp 160), lea64 .rdx (mkAddr .rsp 200), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, ld64 .rdx (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_ext5ScaleBase",
    lea64 .rdi (mkAddr .rsp 120), lea64 .rsi (mkAddr .rsp 160), lea64 .rdx (mkAddr .rsp 200), .call "fn_ext5Sub",
    ld64 .rdi (mkAddr .rsp 32), .call "fn_glInv",
    mov64R .rdi .rax, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_glMul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, mov64R .rdx .rax, .call "fn_ext5ScaleBase",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 40), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 16), .call "fn_ext5Mul",
    ld64 .rdi (mkAddr .rsp 24), lea64 .rsi (mkAddr .rsp 80), lea64 .rdx (mkAddr .rsp 120), .call "fn_ext5Add",
    ld64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, .call "fn_glMul", -- xLeaf^4
    add64I .rsp 248, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.11 Parallel Quadratic Sumcheck Round + Parallel LSB Fold (ALL nThreads! Bit-identical 1T == 2T == 4T!)
-- fn_sumcheckRoundPar(rdi = storeAlphaPtr_or_0)
-- Operates on `(arPolyF, arPolyW, arCurN, arClaim, arFrontCursor)`.
-- Each thread accumulates partial `(c0, h1, c2)` into `arScPartials[tid]`, barrier,
-- `tid == 0` reduces in strict `tid = 0..nThreads-1` order, emits `(c0, c2)`, observes, squeezes `α`,
-- updates `arClaim`, barrier, all threads fold `arPolyF` and `arPolyW` LSB-first, barrier, `tid == 0` swaps!
private def fnSumcheckRoundPar : List AsmItem :=
  -- stack: [rsp+0]=storeAlphaPtr, [rsp+8]=half, [rsp+16..56)=c0, [rsp+56..96)=h1, [rsp+96..136)=c2, [rsp+136..176)=c1
  [ .label "fn_sumcheckRoundPar",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 184,
    st64 (mkAddr .rsp 0) .rdi,
    ld64 .rax (mkAddr .r14 arCurN), shr64I .rax 1, st64 (mkAddr .rsp 8) .rax, -- half = curN / 2
    -- Zero this thread's partial slot arScPartials + tid * 128 (120 B = c0 || h1 || c2)
    ld64 .rdi (mkAddr .rbp regTid), shl64I .rdi 7,
    lea64 .rdi (mkAddr .r14 arScPartials (some .rdi) .one),
    mov64I .rsi 120, .call "fn_memzero",
    -- Accumulate i = tid; i < half; i += nThreads
    ld64 .rbx (mkAddr .rbp regTid),
    .label "fn_scp_acc",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_scp_b0",
    ld64 .r12 (mkAddr .rbp regTid), shl64I .r12 7,
    lea64 .r12 (mkAddr .r14 arScPartials (some .r12) .one), -- partialBase
    imul64I .r13 .rbx 80,           -- 2 * i * 40
    -- c0 += f[2i] * w[2i]
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 arPolyF (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r13) .one),
    .call "fn_ext5Mul",
    mov64R .rdi .r12, mov64R .rsi .r12, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- h1 += f[2i+1] * w[2i+1]
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 (arPolyW + 40) (some .r13) .one),
    .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r12 40), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- df = f[2i+1] - f[2i], dw = w[2i+1] - w[2i], c2 += df * dw
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyF (some .r13) .one),
    .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp1),
    lea64 .rsi (mkAddr .r14 (arPolyW + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r13) .one),
    .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r12 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "fn_scp_acc",
    .label "fn_scp_b0",
    .call "fn_nextBarrier",
    -- tid == 0 reduces partials, emits (c0, c2), observes, squeezes alpha, advances claim!
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_scp_b1",
    lea64 .rdi (mkAddr .rsp 16), mov64I .rsi 120, .call "fn_memzero",
    xor32R .rbx .rbx,
    .label "fn_scp_red",
    ld64 .rax (mkAddr .rbp regNThreads), cmp64R .rbx .rax, .jcc ccAE "fn_scp_chal",
    mov64R .r12 .rbx, shl64I .r12 7, lea64 .r12 (mkAddr .r14 arScPartials (some .r12) .one),
    lea64 .rdi (mkAddr .rsp 16), mov64R .rsi .rdi, mov64R .rdx .r12, .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 56), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r12 40), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 96), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r12 80), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "fn_scp_red",
    .label "fn_scp_chal",
    -- c1 = ((claim - c0) - c0) - c2
    lea64 .rdi (mkAddr .rsp 136), lea64 .rsi (mkAddr .r14 arClaim), lea64 .rdx (mkAddr .rsp 16), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rsp 136), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 16), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rsp 136), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 96), .call "fn_ext5Sub",
    -- Push (c0, c2) to front cursor and observe under .whirSumcheck
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .rsp 16), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rdi (mkAddr .r14 arFrontCursor), add64I .rdi 40,
    lea64 .rsi (mkAddr .rsp 96), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rsi (mkAddr .r14 arFrontCursor),
    mov64R .rax .rsi, add64I .rax 80, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), mov64I .rdx 80, .call "fn_chalObserveTagged",
    -- Squeeze alpha -> arCurAlpha (and optional storeAlphaPtr)
    lea64 .rdi (mkAddr .r14 arCurAlpha), .call "fn_chalSampleExt5",
    ld64 .rdi (mkAddr .rsp 0), test64R .rdi .rdi, .jcc ccE "fn_scp_adv",
    lea64 .rsi (mkAddr .r14 arCurAlpha), mov64I .rdx 40, .call "fn_memcpy",
    .label "fn_scp_adv",
    -- claim := c0 + alpha * (c1 + alpha * c2)
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), lea64 .rdx (mkAddr .rsp 96), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 136), mov64R .rdx .rdi, .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .rsp 16), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    .label "fn_scp_b1",
    .call "fn_nextBarrier",
    -- Parallel LSB fold of f and w: i = tid; i < half; i += nThreads
    ld64 .rbx (mkAddr .rbp regTid),
    .label "fn_scp_fold",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_scp_b2",
    imul64I .r12 .rbx 80,           -- 2*i*40
    imul64I .r13 .rbx 40,           -- i*40
    -- fNext[i] = f[2i] + alpha * (f[2i+1] - f[2i])
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r12) .one),
    lea64 .rdx (mkAddr .r14 arPolyF (some .r12) .one), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyFNext (some .r13) .one),
    lea64 .rsi (mkAddr .r14 arPolyF (some .r12) .one), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- wNext[i] = w[2i] + alpha * (w[2i+1] - w[2i])
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyW + 40) (some .r12) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r12) .one), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyWNext (some .r13) .one),
    lea64 .rsi (mkAddr .r14 arPolyW (some .r12) .one), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "fn_scp_fold",
    .label "fn_scp_b2",
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_scp_b3",
    ld64 .rax (mkAddr .rsp 8), st64 (mkAddr .r14 arCurN) .rax,
    imul64I .rdx .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyF), lea64 .rsi (mkAddr .r14 arPolyFNext), .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 8), imul64I .rdx .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyW), lea64 .rsi (mkAddr .r14 arPolyWNext), .call "fn_memcpy",
    .label "fn_scp_b3",
    .call "fn_nextBarrier",
    add64I .rsp 184, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.12 Top-Level Multi-Threaded `cx_worker(rdi=region, rsi=nThreads, rdx=tid, rcx=zkFlag, r8=zkSeedBytes)`
private def fnWorkerP1 : List AsmItem :=
  -- Local stack (88 B, 16 B aligned after 6 pushes + ret + sub 88):
  --   [rsp+0]  = scratch0
  --   [rsp+8]  = scratch1
  --   [rsp+16] = scratch2
  --   [rsp+24] = scratch3
  --   [rsp+32..72) = scratchFp5 (40 B)
  [ pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 88,
    mov64R .rbp .rdi,
    mov64I .r14 proverSharedArenaBase,
    mov64I .r15 rodataBase,
    st64 (mkAddr .rbp regNThreads) .rsi,
    st64 (mkAddr .rbp regTid) .rdx,
    st64 (mkAddr .rbp regSeedBytesArg) .r8,
    xor32R .rax .rax, test64R .rcx .rcx, .jcc ccE "wk_zk0", mov64I .rax 1,
    .label "wk_zk0",
    st64 (mkAddr .rbp regZkFlag) .rax,
    xor32R .r9 .r9, st64 (mkAddr .rbp regBarrierGen) .r9,

    -- ===== P1-1.A FAIL-CLOSED CHECK ON ALL THREADS BEFORE FIRST BARRIER! =====
    -- When zkFlag == 1: require zkSeedBytesArg >= 32 AND non-zero 32 B seed at [ctrlBase + proverSeedOff..+80)!
    test64R .rax .rax, .jcc ccE "wk_cfg_trans",
    cmp64I .r8 minWhirZkSeedBytes, .jcc ccB "wk_fail_closed",
    mov64I .r9 (ctrlBase + proverSeedOff),
    ld64 .r10 (mkAddr .r9 0), ld64 .r11 (mkAddr .r9 8), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 16), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 24), or64R .r10 .r11,
    test64R .r10 .r10, .jcc ccE "wk_fail_closed",

    -- ZK mode constants (pExt: m=9, N=512, C+5=7, logDom0=12, logLeaves0=10, pay0=224, logDom1=11, logLeaves1=9, fln=5)
    mov64I .rax 7,    st64 (mkAddr .rbp regNumR0Cols) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNR0) .rax,
    mov64I .rax 12,   st64 (mkAddr .rbp regLogDom0) .rax,
    mov64I .rax 4096, st64 (mkAddr .rbp regDomN0) .rax,
    mov64I .rax 10,   st64 (mkAddr .rbp regLogLeaves0) .rax,
    mov64I .rax 1024, st64 (mkAddr .rbp regNumLeaves0) .rax,
    mov64I .rax 224,  st64 (mkAddr .rbp regPayloadBytes0) .rax,
    mov64I .rax 11,   st64 (mkAddr .rbp regLogDom1) .rax,
    mov64I .rax 2048, st64 (mkAddr .rbp regDomN1) .rax,
    mov64I .rax 9,    st64 (mkAddr .rbp regLogLeaves1) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNumLeaves1) .rax,
    mov64I .rax 32,   st64 (mkAddr .rbp regResLen) .rax,
    mov64I .rax 5,    st64 (mkAddr .rbp regFln) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirZkLeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirNodeOff),   st64 (mkAddr .rbp regCompInitPtr) .rax,
    .jmp "wk_p0",

    -- Transparent mode constants (m=8, N=256, C=2, logDom0=11, logLeaves0=9, pay0=64, logDom1=10, logLeaves1=8, fln=4)
    .label "wk_cfg_trans",
    mov64I .rax 2,    st64 (mkAddr .rbp regNumR0Cols) .rax,
    mov64I .rax 256,  st64 (mkAddr .rbp regNR0) .rax,
    mov64I .rax 11,   st64 (mkAddr .rbp regLogDom0) .rax,
    mov64I .rax 2048, st64 (mkAddr .rbp regDomN0) .rax,
    mov64I .rax 9,    st64 (mkAddr .rbp regLogLeaves0) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNumLeaves0) .rax,
    mov64I .rax 64,   st64 (mkAddr .rbp regPayloadBytes0) .rax,
    mov64I .rax 10,   st64 (mkAddr .rbp regLogDom1) .rax,
    mov64I .rax 1024, st64 (mkAddr .rbp regDomN1) .rax,
    mov64I .rax 8,    st64 (mkAddr .rbp regLogLeaves1) .rax,
    mov64I .rax 256,  st64 (mkAddr .rbp regNumLeaves1) .rax,
    mov64I .rax 16,   st64 (mkAddr .rbp regResLen) .rax,
    mov64I .rax 4,    st64 (mkAddr .rbp regFln) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirLeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirNodeOff), st64 (mkAddr .rbp regCompInitPtr) .rax,

    -- ===== PHASE 0 (tid == 0): Prepare 32 B Master Seed + Salt H1 States (if ZK) =====
    .label "wk_p0",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b0",
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_b0",
    -- Copy 32 B masterSeed from [ctrlBase + proverSeedOff..+80) -> arMasterSeed32
    lea64 .rdi (mkAddr .r14 arMasterSeed32), mov64I .rsi (ctrlBase + proverSeedOff),
    mov64I .rdx 32, .call "fn_memcpy",
    -- Precompute arSeedMixH1 = compress(initState(64, 32, "", "ix/v7zk/seedmix\0"), pad128(masterSeed32), 128, 0, false)
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .r14 arMasterSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SeedMixInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSeedMixH1), .call "fn_b2bCompress1",
    -- Derive Round-0 salt H1 (tag=3, idx=0)
    mov64I .rdi 3, xor32R .rsi .rsi, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .rbp regSubSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SaltInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSaltH1_0), .call "fn_b2bCompress1",
    -- Derive Round-1 salt H1 (tag=3, idx=1)
    mov64I .rdi 3, mov64I .rsi 1, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .rbp regSubSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SaltInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSaltH1_1), .call "fn_b2bCompress1",

    .label "wk_b0",
    .call "fn_nextBarrier",

    -- ===== PHASE 1 (ALL nThreads): Parallel MSB Blinding / ZOOK Masks + Round-0 Coset LDE (`goldilocks_butterfly_8way_zmm`) =====
    ld64 .rbx (mkAddr .rbp regTid), -- c = tid; c < numR0Cols; c += nThreads
    .label "wk_p1_col",
    ld64 .rax (mkAddr .rbp regNumR0Cols), cmp64R .rbx .rax, .jcc ccAE "wk_b1",
    mov64R .r12 .rbx, shl64I .r12 12, lea64 .r12 (mkAddr .r14 arExtCols (some .r12) .one), -- extColPtr (stride 0x1000)
    cmp64I .rbx whirNumCols, .jcc ccAE "wk_p1_mask",
    -- Witness column c ∈ {0, 1}: copy base 256 u64s from roBaseCols + c*2048
    mov64R .rdi .r12,
    mov64R .rsi .rbx, shl64I .rsi 11, lea64 .rsi (mkAddr .r15 roBaseColsOff (some .rsi) .one),
    mov64I .rdx 2048, .call "fn_memcpy",
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p1_lde",
    -- MSB blinding upper half [256..511]: deriveSubSeed(1, c) -> csprngFillBase(256)
    mov64I .rdi 1, mov64R .rsi .rbx, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regSubSeed32), lea64 .rsi (mkAddr .r12 2048), mov64I .rdx 256,
    .call "fn_csprngFillBase",
    .jmp "wk_p1_lde",
    -- ZOOK mask column c ∈ {2..6}: deriveSubSeed(2, c - 2) -> csprngFillBase(512)
    .label "wk_p1_mask",
    mov64I .rdi 2, mov64R .rsi .rbx, sub64I .rsi 2,
    lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regSubSeed32), mov64R .rsi .r12, mov64I .rdx 512,
    .call "fn_csprngFillBase",
    -- Coset shift by 7^i, zero-pad to domN0, bitRev -> DIT NTT (AVX-512) -> bitRev into arLde0[c]!
    .label "wk_p1_lde",
    mov64R .r13 .rbx, shl64I .r13 15, lea64 .r13 (mkAddr .r14 arLde0 (some .r13) .one), -- ldePtr (stride 0x8000)
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regDomN0), shl64I .rsi 3, .call "fn_memzero",
    xor32R .r8 .r8,                 -- i = 0 .. nR0 - 1
    .label "wk_p1_sc",
    ld64 .rax (mkAddr .rbp regNR0), cmp64R .r8 .rax, .jcc ccAE "wk_p1_ntt",
    pushR .r8,
    ld64 .rdi (mkAddr .r12 0 (some .r8) .eight),
    ld64 .rsi (mkAddr .r15 roShiftPowsOff (some .r8) .eight),
    .call "fn_glMul",
    popR .r8,
    st64 (mkAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "wk_p1_sc",
    .label "wk_p1_ntt",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), .call "fn_bitRevPermute",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), lea64 .rdx (mkAddr .r15 roFwdTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm` on stages 3..logDom0-1!
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), .call "fn_bitRevPermute",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p1_col",

    .label "wk_b1",
    .call "fn_nextBarrier" ]

private def fnWorkerP2 : List AsmItem :=
  [ -- ===== PHASE 2 (ALL nThreads): Parallel Round-0 Leaf Packing + 8-Way Salts + 8-Way Merkle Leaves =====
    ld64 .rbx (mkAddr .rbp regTid), -- g = tid; g < numLeaves0 / 8; g += nThreads
    ld64 .r12 (mkAddr .rbp regNumLeaves0), shr64I .r12 3,
    .label "wk_p2_grp",
    cmp64R .rbx .r12, .jcc ccAE "wk_b2",
    mov64R .r13 .rbx, shl64I .r13 3, -- startLeaf = 8 * g
    -- Pack 8 column-major leaves (each leaf: numR0Cols × 4 × 8 B) into arR0Payloads
    xor32R .rcx .rcx,               -- l = 0..7
    .label "wk_p2_pl",
    cmp64I .rcx 8, .jcc ccAE "wk_p2_salt",
    mov64R .rax .r13, add64R .rax .rcx, -- leafIdx = startLeaf + l
    ld64 .rdx (mkAddr .rbp regPayloadBytes0),
    mov64R .rdi .rax, imul64R .rdi .rdx, lea64 .rdi (mkAddr .r14 arR0Payloads (some .rdi) .one),
    shl64I .rax 5,                  -- baseRow * 8 = (leafIdx * 4) * 8 = leafIdx * 32
    xor32R .r8 .r8,                 -- col c = 0..numR0Cols-1
    .label "wk_p2_pc",
    ld64 .rdx (mkAddr .rbp regNumR0Cols), cmp64R .r8 .rdx, .jcc ccAE "wk_p2_pln",
    mov64R .rsi .r8, shl64I .rsi 15, add64R .rsi .rax,
    lea64 .rsi (mkAddr .r14 arLde0 (some .rsi) .one),
    ld64 .r9 (mkAddr .rsi 0),  st64 (mkAddr .rdi 0)  .r9,
    ld64 .r9 (mkAddr .rsi 8),  st64 (mkAddr .rdi 8)  .r9,
    ld64 .r9 (mkAddr .rsi 16), st64 (mkAddr .rdi 16) .r9,
    ld64 .r9 (mkAddr .rsi 24), st64 (mkAddr .rdi 24) .r9,
    add64I .rdi 32, add64I .r8 1, .jmp "wk_p2_pc",
    .label "wk_p2_pln",
    add64I .rcx 1, .jmp "wk_p2_pl",
    .label "wk_p2_salt",
    xor32R .rcx .rcx,               -- saltsPtr = 0 if transparent
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p2_hash",
    mov64R .rcx .r13, shl64I .rcx 6, lea64 .rcx (mkAddr .r14 arR0Salts (some .rcx) .one),
    pushR .rcx,
    lea64 .rdi (mkAddr .r14 arSaltH1_0),
    ld64 .rsi (mkAddr .rbp regNumLeaves0),
    mov64R .rdx .r13,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_p2_hash",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    ld64 .rdx (mkAddr .rbp regPayloadBytes0),
    mov64R .rsi .r13, imul64R .rsi .rdx, lea64 .rsi (mkAddr .r14 arR0Payloads (some .rsi) .one),
    mov64R .r8 .r13, shl64I .r8 6, lea64 .r8 (mkAddr .r14 arTree0 (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p2_grp",

    .label "wk_b2",
    .call "fn_nextBarrier",

    -- ===== PHASE 3 (ALL nThreads): Parallel 8-Way Round-0 Merkle Internal Layers =====
    lea64 .rdi (mkAddr .r14 arTree0),
    ld64 .rsi (mkAddr .rbp regLogLeaves0),
    .call "fn_buildMerkleInternalPar", -- rax = root0Off
    st64 (mkAddr .rsp 0) .rax,

    -- ===== PHASE 4a (tid == 0): eqEvalTable(evalPoint), root0, ZOOK maskTarget/zookRho, batchGamma =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b4a",
    -- Store root0
    lea64 .rdi (mkAddr .r14 arRoot0),
    ld64 .rsi (mkAddr .rsp 0), lea64 .rsi (mkAddr .r14 arTree0 (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    -- Build eqEvalTable(whirEvalPoint) in arPolyW[0..255] (downward in-place loop!)
    lea64 .rdi (mkAddr .r14 arPolyW), mov64I .rsi 20480, .call "fn_memzero",
    mov64I .rax 1, st64 (mkAddr .r14 arPolyW) .rax, -- W[0] = 1
    xor32R .rbx .rbx,               -- idx = 0..7
    mov64I .r12 1,                  -- len = 1
    .label "wk_eq_dim",
    cmp64I .rbx whirLogNumRows, .jcc ccAE "wk_eq_done",
    imul64I .rsi .rbx 40, lea64 .rsi (mkAddr .r15 roEvalPointOff (some .rsi) .one),
    st64 (mkAddr .rsp 8) .rsi,      -- rPtr
    lea64 .rdi (mkAddr .rsp 32), .call "fn_ext5OneMinus", -- [rsp+32..72) = 1 - r
    mov64R .r13 .r12,               -- i = len down to 1 -> i-1
    .label "wk_eq_i",
    test64R .r13 .r13, .jcc ccE "wk_eq_dn",
    sub64I .r13 1,
    -- W[i + len] = W[i] * r
    mov64R .rax .r13, add64R .rax .r12, imul64I .rdi .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyW (some .rdi) .one),
    imul64I .rsi .r13 40, lea64 .rsi (mkAddr .r14 arPolyW (some .rsi) .one),
    ld64 .rdx (mkAddr .rsp 8), .call "fn_ext5Mul",
    -- W[i] = W[i] * (1 - r)
    imul64I .rdi .r13 40, lea64 .rdi (mkAddr .r14 arPolyW (some .rdi) .one),
    mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 32), .call "fn_ext5Mul",
    .jmp "wk_eq_i",
    .label "wk_eq_dn",
    shl64I .r12 1, add64I .rbx 1, .jmp "wk_eq_dim",
    .label "wk_eq_done",
    -- Init arOutFront with 4-byte Ix 0.6.0 header + root0 (64 B)
    lea64 .r12 (mkAddr .r14 arOutFront),
    mov32I .rax 0x060004F9,
    ld64 .rcx (mkAddr .rbp regZkFlag), test64R .rcx .rcx, .jcc ccE "wk_hdr_st",
    mov32I .rax 0x060005F9,
    .label "wk_hdr_st",
    st32 (mkAddr .r12 0) .rax, add64I .r12 4,
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arRoot0), mov64I .rdx 64, .call "fn_memcpy",
    add64I .r12 64, st64 (mkAddr .r14 arFrontCursor) .r12,
    -- Init V7Challenger from roChalInitTrans / roChalInitZk
    lea64 .rdi (mkAddr .r14 arChalState),
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccNE "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitTransOff), .jmp "wk_ch_cp",
    .label "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitZkOff),
    .label "wk_ch_cp",
    mov64I .rdx 64, .call "fn_memcpy",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalRound) .rax, st64 (mkAddr .r14 arChalPendLen) .rax,
    st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    lea64 .rdi (mkAddr .r14 arRoot0), mov64I .rsi 64, .call "fn_chalObserve",
    -- Branch on ZK vs Transparent for P0-1.1 strict ZOOK order!
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p4_trans",
    -- Compute maskTarget = ∑_{i=0}^{255} maskCoeff(i) * W[i] (since W[256..511] = 0!)
    lea64 .rdi (mkAddr .r14 arMaskTarget), mov64I .rsi 40, .call "fn_memzero",
    xor32R .rbx .rbx,
    .label "wk_mt_loop",
    cmp64I .rbx 256, .jcc ccAE "wk_mt_emit",
    ld64 .rax (mkAddr .r14 (arExtCols + 2 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 3 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 4 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 5 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 6 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi,
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arPolyW (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arMaskTarget), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "wk_mt_loop",
    .label "wk_mt_emit",
    -- STRICT P0-1.1: emit & observe maskTarget under .whirSumcheck BEFORE squeezing zookRho & batchGamma!
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arMaskTarget), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), lea64 .rsi (mkAddr .r14 arMaskTarget), mov64I .rdx 40,
    .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 arZookRho), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arBatchGamma), .call "fn_chalSampleExt5",
    -- claim = targets[0] + batchGamma * targets[1] + zookRho * maskTarget
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    lea64 .rdx (mkAddr .r15 (roTargetsOff + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .r15 roTargetsOff),
    lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arZookRho),
    lea64 .rdx (mkAddr .r14 arMaskTarget), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    .jmp "wk_b4a",
    .label "wk_p4_trans",
    lea64 .rdi (mkAddr .r14 arBatchGamma), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    lea64 .rdx (mkAddr .r15 (roTargetsOff + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .r15 roTargetsOff),
    lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",

    .label "wk_b4a",
    .call "fn_nextBarrier",

    -- ===== PHASE 4b (ALL nThreads): Parallel Virtual Polynomial `arPolyF[0..nR0-1]` =====
    ld64 .rbx (mkAddr .rbp regTid),
    .label "wk_p4b_loop",
    ld64 .rax (mkAddr .rbp regNR0), cmp64R .rbx .rax, .jcc ccAE "wk_b4b",
    -- acc = extCols[1][i] * batchGamma + embed(extCols[0][i])
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    ld64 .rdx (mkAddr .r14 (arExtCols + 0x1000) (some .rbx) .eight), .call "fn_ext5ScaleBase",
    ld64 .rdi (mkAddr .rbp regTmp0),
    ld64 .rsi (mkAddr .r14 arExtCols (some .rbx) .eight), .call "fn_glAdd",
    st64 (mkAddr .rbp regTmp0) .rax,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p4b_st",
    ld64 .rax (mkAddr .r14 (arExtCols + 2 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 3 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 4 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 5 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 6 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp1), lea64 .rsi (mkAddr .r14 arZookRho), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Add",
    .label "wk_p4b_st",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arPolyF (some .rdi) .one),
    lea64 .rsi (mkAddr .rbp regTmp0), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p4b_loop",

    .label "wk_b4b",
    .call "fn_nextBarrier",

    -- ===== PHASE 4c (tid == 0): Round-0 OOD Samples + Glue into (arPolyW, arClaim) =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b4c",
    ld64 .rax (mkAddr .rbp regNR0), st64 (mkAddr .r14 arCurN) .rax,
    -- Batch-squeeze both OOD0 points first!
    lea64 .rdi (mkAddr .r14 arOod0Pts), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 (arOod0Pts + 40)), .call "fn_chalSampleExt5",
    -- Evaluate, emit, and observe both OOD0 values
    lea64 .rdi (mkAddr .r14 arOod0Vals), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .rbp regNR0), lea64 .rcx (mkAddr .r14 arOod0Pts), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arOod0Vals), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 arOod0Vals), mov64I .rdx 40, .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 (arOod0Vals + 40)), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .rbp regNR0), lea64 .rcx (mkAddr .r14 (arOod0Pts + 40)), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 (arOod0Vals + 40)), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 (arOod0Vals + 40)), mov64I .rdx 40, .call "fn_chalObserveTagged",
    -- Squeeze combRand, glue OOD0 claims with combRand^1 and combRand^2
    lea64 .rdi (mkAddr .r14 arCombRand), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .rbp regNR0),
    lea64 .rdx (mkAddr .r14 arCombRand), lea64 .rcx (mkAddr .r14 arOod0Pts), .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCombRand), lea64 .rdx (mkAddr .r14 arOod0Vals), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- combRand^2 -> rsp+32
    lea64 .rdi (mkAddr .rsp 32), lea64 .rsi (mkAddr .r14 arCombRand), mov64R .rdx .rsi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .rbp regNR0),
    lea64 .rdx (mkAddr .rsp 32), lea64 .rcx (mkAddr .r14 (arOod0Pts + 40)), .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32), lea64 .rdx (mkAddr .r14 (arOod0Vals + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",

    .label "wk_b4c",
    .call "fn_nextBarrier" ]

private def fnWorkerP3 : List AsmItem :=
  [ -- ===== PHASE 5 (Round 0): 2 Parallel Sumcheck Rounds + Parallel Round-1 Ext5 Coset LDE & Merkle =====
    lea64 .rdi (mkAddr .r14 arRoundAlphas), .call "fn_sumcheckRoundPar",
    lea64 .rdi (mkAddr .r14 (arRoundAlphas + 40)), .call "fn_sumcheckRoundPar",

    -- Parallel 5-coordinate Ext5 Coset LDE of `arPolyF[0..curN-1]` (`goldilocks_butterfly_8way_zmm`!)
    ld64 .rbx (mkAddr .rbp regTid), -- coord = tid; coord < 5; coord += nThreads
    .label "wk_r1_coord",
    cmp64I .rbx 5, .jcc ccAE "wk_r1_b0",
    mov64R .r13 .rbx, shl64I .r13 14, lea64 .r13 (mkAddr .r14 arLde1Coords (some .r13) .one), -- stride 0x4000
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regDomN1), shl64I .rsi 3, .call "fn_memzero",
    xor32R .r12 .r12,
    .label "wk_r1_sc",
    ld64 .rax (mkAddr .r14 arCurN), cmp64R .r12 .rax, .jcc ccAE "wk_r1_ntt",
    imul64I .rax .r12 40, lea64 .rax (mkAddr .r14 arPolyF (some .rax) .one),
    ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rsi (mkAddr .r15 roShiftPowsOff (some .r12) .eight),
    .call "fn_glMul",
    st64 (mkAddr .r13 0 (some .r12) .eight) .rax,
    add64I .r12 1, .jmp "wk_r1_sc",
    .label "wk_r1_ntt",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), .call "fn_bitRevPermute",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), lea64 .rdx (mkAddr .r15 roFwdTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm`!
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), .call "fn_bitRevPermute",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_r1_coord",

    .label "wk_r1_b0",
    .call "fn_nextBarrier",

    -- Parallel Round-1 Leaf Packing (4 × Fp5 = 160 B per leaf) + 8-Way Salts + 8-Way Merkle Leaves
    ld64 .rbx (mkAddr .rbp regTid),
    ld64 .r12 (mkAddr .rbp regNumLeaves1), shr64I .r12 3,
    .label "wk_r1_grp",
    cmp64R .rbx .r12, .jcc ccAE "wk_r1_b1",
    mov64R .r13 .rbx, shl64I .r13 3, -- startLeaf = 8 * g
    xor32R .rcx .rcx,               -- l = 0..7
    .label "wk_r1_pl",
    cmp64I .rcx 8, .jcc ccAE "wk_r1_salt",
    mov64R .rax .r13, add64R .rax .rcx, -- leafIdx
    imul64I .rdi .rax 160, lea64 .rdi (mkAddr .r14 arR1Payloads (some .rdi) .one),
    shl64I .rax 2,                  -- baseRow = leafIdx * 4
    xor32R .r8 .r8,                 -- u = 0..3
    .label "wk_r1_pu",
    cmp64I .r8 4, .jcc ccAE "wk_r1_pln",
    mov64R .rdx .rax, add64R .rdx .r8, -- row = baseRow + u
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 0 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 0)  .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 1 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 8)  .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 2 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 16) .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 3 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 24) .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 4 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 32) .r9,
    add64I .rdi 40, add64I .r8 1, .jmp "wk_r1_pu",
    .label "wk_r1_pln",
    add64I .rcx 1, .jmp "wk_r1_pl",
    .label "wk_r1_salt",
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_r1_hash",
    mov64R .rcx .r13, shl64I .rcx 6, lea64 .rcx (mkAddr .r14 arR1Salts (some .rcx) .one),
    pushR .rcx,
    lea64 .rdi (mkAddr .r14 arSaltH1_1), ld64 .rsi (mkAddr .rbp regNumLeaves1), mov64R .rdx .r13,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_r1_hash",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    imul64I .rsi .r13 160, lea64 .rsi (mkAddr .r14 arR1Payloads (some .rsi) .one),
    mov64I .rdx 160,
    mov64R .r8 .r13, shl64I .r8 6, lea64 .r8 (mkAddr .r14 arTree1 (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_r1_grp",

    .label "wk_r1_b1",
    .call "fn_nextBarrier",

    -- Parallel 8-Way Round-1 Merkle Internal Tree
    lea64 .rdi (mkAddr .r14 arTree1), ld64 .rsi (mkAddr .rbp regLogLeaves1),
    .call "fn_buildMerkleInternalPar",
    st64 (mkAddr .rsp 8) .rax,      -- root1Off

    -- ===== PHASE 5b (tid == 0): root1, OOD1, PoW0 (8-way AVX-512), Queries0, Open0, Fold0, Shift Glue =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_r1_b2",
    lea64 .rdi (mkAddr .r14 arRoot1),
    ld64 .rsi (mkAddr .rsp 8), lea64 .rsi (mkAddr .r14 arTree1 (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arRoot1), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 64, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r14 arRoot1), mov64I .rsi 64, .call "fn_chalObserve",
    -- Batch-squeeze OOD1 points, evaluate on arPolyF[0..curN-1], emit & observe
    lea64 .rdi (mkAddr .r14 arOod1Pts), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 (arOod1Pts + 40)), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arOod1Vals), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .r14 arCurN), lea64 .rcx (mkAddr .r14 arOod1Pts), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arOod1Vals), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 arOod1Vals), mov64I .rdx 40, .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 (arOod1Vals + 40)), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .r14 arCurN), lea64 .rcx (mkAddr .r14 (arOod1Pts + 40)), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 (arOod1Vals + 40)), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 (arOod1Vals + 40)), mov64I .rdx 40, .call "fn_chalObserveTagged",
    -- Round-0 PoW grinding (4 bits, 8-way AVX-512)
    mov64I .rdi whirQueryPowBits, .call "fn_whirGrindPow8Way",
    ld64 .rdi (mkAddr .r14 arFrontCursor), st64 (mkAddr .rdi 0) .rax,
    add64I .rdi 8, st64 (mkAddr .r14 arFrontCursor) .rdi,
    -- Sample 6 Round-0 queries
    xor32R .rbx .rbx,
    .label "wk_q0_loop",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_open0",
    .call "fn_chalSampleU64",
    ld64 .rcx (mkAddr .rbp regLogLeaves0), mov64I .rdx 1, shl64CL .rdx, sub64I .rdx 1,
    and64R .rax .rdx,
    st64 (mkAddr .r14 arQueries0 (some .rbx) .eight) .rax,
    st64 (mkAddr .r14 arFrontierA (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_q0_loop",
    -- Emit Round-0 pruned opening into arOpenBuf0!
    .label "wk_open0",
    mov64I .rax whirQueries0, st64 (mkAddr .rbp regOpenQCount) .rax,
    ld64 .rax (mkAddr .rbp regPayloadBytes0), st64 (mkAddr .rbp regOpenPayBytes) .rax,
    lea64 .rdi (mkAddr .r14 arOpenBuf0),
    lea64 .rsi (mkAddr .r14 arTree0),
    lea64 .rdx (mkAddr .r14 arR0Payloads),
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_open0_c",
    lea64 .rcx (mkAddr .r14 arR0Salts),
    .label "wk_open0_c",
    ld64 .r8 (mkAddr .rbp regLogLeaves0),
    .call "fn_emitWhirOpening",
    st64 (mkAddr .r14 arOpen0Len) .rax,
    -- Fold all 6 Round-0 queried coset leaves -> arFoldedPts[0..5], arFoldedVals[0..5]
    xor32R .rbx .rbx,               -- i = 0..5
    .label "wk_f0_loop",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_shift_glue",
    ld64 .r12 (mkAddr .r14 arQueries0 (some .rbx) .eight), -- q
    -- Build 4 combined Ext5 lanes in arLaneVals[0..3] for leaf q
    mov64R .r13 .r12, shl64I .r13 2, -- baseRow = 4 * q
    xor32R .r8 .r8,                 -- u = 0..3
    .label "wk_f0_u",
    cmp64I .r8 4, .jcc ccAE "wk_f0_fold",
    pushR .r8,
    mov64R .rax .r13, add64R .rax .r8, -- row = baseRow + u
    st64 (mkAddr .rsp 24) .rax,     -- save row (offset 16 + 8!)
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    ld64 .rdx (mkAddr .r14 (arLde0 + 0x8000) (some .rax) .eight), .call "fn_ext5ScaleBase",
    ld64 .rax (mkAddr .rsp 24),
    ld64 .rdi (mkAddr .rbp regTmp0),
    ld64 .rsi (mkAddr .r14 arLde0 (some .rax) .eight), .call "fn_glAdd",
    st64 (mkAddr .rbp regTmp0) .rax,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_f0_ust",
    ld64 .rcx (mkAddr .rsp 24),
    ld64 .rax (mkAddr .r14 (arLde0 + 2 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 3 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 4 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 5 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 6 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp1), lea64 .rsi (mkAddr .r14 arZookRho), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Add",
    .label "wk_f0_ust",
    popR .r8,
    imul64I .rdi .r8 40, lea64 .rdi (mkAddr .r14 arLaneVals (some .rdi) .one),
    lea64 .rsi (mkAddr .rbp regTmp0), mov64I .rdx 40, .call "fn_memcpy",
    add64I .r8 1, .jmp "wk_f0_u",
    .label "wk_f0_fold",
    -- xLeaf = 7 * ω_{logDom0}^{bitRev(q, logLeaves0)}
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regLogLeaves0), .call "fn_bitRev",
    mov64R .rsi .rax,
    ld64 .rdi (mkAddr .r15 (roGlConstsOff + 56)), -- ω_11 (transparent)
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_f0_pow",
    ld64 .rdi (mkAddr .r15 (roGlConstsOff + 64)), -- ω_12 (ZK)
    .label "wk_f0_pow",
    .call "fn_glPow",
    mov64R .rdi .rax, mov64I .rsi whirCosetShift.toNat, .call "fn_glMul", -- xLeaf
    mov64R .rdi .rax,
    lea64 .rsi (mkAddr .r14 arRoundAlphas),
    lea64 .rdx (mkAddr .r14 (arRoundAlphas + 40)),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arFoldedVals (some .rcx) .one),
    .call "fn_foldCosetLeaf4",      -- rax = foldedPtBase
    pushR .rax,
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arFoldedPts (some .rdi) .one),
    mov64I .rsi 40, .call "fn_memzero",
    popR .rax,
    imul64I .rdi .rbx 40, st64 (mkAddr .r14 arFoldedPts (some .rdi) .one) .rax,
    add64I .rbx 1, .jmp "wk_f0_loop",
    -- Sample shiftRand & glue OOD1[0..1] + folded0[0..5] into (arPolyW, arClaim)
    .label "wk_shift_glue",
    lea64 .rdi (mkAddr .r14 arShiftRand), .call "fn_chalSampleExt5",
    -- [rsp+32..72) = curPow = shiftRand^1
    lea64 .rdi (mkAddr .rsp 32), lea64 .rsi (mkAddr .r14 arShiftRand), mov64I .rdx 40, .call "fn_memcpy",
    -- Glue OOD1[0], OOD1[1]
    xor32R .rbx .rbx,
    .label "wk_sg_ood",
    cmp64I .rbx 2, .jcc ccAE "wk_sg_q",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .r14 arCurN),
    lea64 .rdx (mkAddr .rsp 32),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arOod1Pts (some .rcx) .one),
    .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32),
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arOod1Vals (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r14 arShiftRand), .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "wk_sg_ood",
    .label "wk_sg_q",
    xor32R .rbx .rbx,
    .label "wk_sg_ql",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_r1_b2",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .r14 arCurN),
    lea64 .rdx (mkAddr .rsp 32),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arFoldedPts (some .rcx) .one),
    .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32),
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arFoldedVals (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r14 arShiftRand), .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "wk_sg_ql",

    .label "wk_r1_b2",
    .call "fn_nextBarrier" ]

private def fnWorkerP4 : List AsmItem :=
  [ -- ===== PHASE 6 (Round 1 Final + Terminal Sumcheck + Two-Cursor Assembly + Key Zeroize) =====
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",

    -- tid == 0 emits residual poly, PoW1, queries1, open1, then ALL threads run terminal `fln` sumcheck!
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_p6_b0",
    ld64 .rbx (mkAddr .rbp regResLen), imul64I .rbx .rbx 40, -- resBytesLen (640 or 1280)
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arPolyF), mov64R .rdx .rbx, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64R .rax .rbx, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), lea64 .rsi (mkAddr .r14 arPolyF), mov64R .rdx .rbx,
    .call "fn_chalObserveTagged",
    -- Round-1 PoW grinding (4 bits, 8-way AVX-512)
    mov64I .rdi whirQueryPowBits, .call "fn_whirGrindPow8Way",
    ld64 .rdi (mkAddr .r14 arFrontCursor), st64 (mkAddr .rdi 0) .rax,
    add64I .rdi 8, st64 (mkAddr .r14 arFrontCursor) .rdi,
    -- Sample 4 Round-1 queries
    xor32R .rbx .rbx,
    .label "wk_q1_loop",
    cmp64I .rbx whirQueries1, .jcc ccAE "wk_open1",
    .call "fn_chalSampleU64",
    ld64 .rcx (mkAddr .rbp regLogLeaves1), mov64I .rdx 1, shl64CL .rdx, sub64I .rdx 1,
    and64R .rax .rdx,
    st64 (mkAddr .r14 arQueries1 (some .rbx) .eight) .rax,
    st64 (mkAddr .r14 arFrontierA (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_q1_loop",
    -- Emit Round-1 pruned opening into arOpenBuf1!
    .label "wk_open1",
    mov64I .rax whirQueries1, st64 (mkAddr .rbp regOpenQCount) .rax,
    mov64I .rax 160, st64 (mkAddr .rbp regOpenPayBytes) .rax,
    lea64 .rdi (mkAddr .r14 arOpenBuf1),
    lea64 .rsi (mkAddr .r14 arTree1),
    lea64 .rdx (mkAddr .r14 arR1Payloads),
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_open1_c",
    lea64 .rcx (mkAddr .r14 arR1Salts),
    .label "wk_open1_c",
    ld64 .r8 (mkAddr .rbp regLogLeaves1),
    .call "fn_emitWhirOpening",
    st64 (mkAddr .r14 arOpen1Len) .rax,

    .label "wk_p6_b0",
    .call "fn_nextBarrier",

    -- Terminal `fln` sumcheck rounds (4 transparent, 5 ZK) across all threads (barrier-synchronized!)
    xor32R .rbx .rbx,
    .label "wk_term_sc",
    ld64 .rax (mkAddr .rbp regFln), cmp64R .rbx .rax, .jcc ccAE "wk_fin",
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",
    add64I .rbx 1, .jmp "wk_term_sc",

    -- Finalize proof on tid == 0: append openBuf1 then openBuf0, wipe seed/key material, publish stdout slice!
    .label "wk_fin",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_exit_ok",
    ld64 .r12 (mkAddr .r14 arFrontCursor),
    -- Append arOpenBuf1 (Round 1 opening first)
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arOpenBuf1), ld64 .rdx (mkAddr .r14 arOpen1Len), .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arOpen1Len), add64R .r12 .rax,
    -- Append arOpenBuf0 (Round 0 opening last — read first by back cursor!)
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arOpenBuf0), ld64 .rdx (mkAddr .r14 arOpen0Len), .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arOpen0Len), add64R .r12 .rax,
    -- Zeroize all sensitive ZK seed & keyed BLAKE2b state slots in shared arena [arMasterSeed32..+256)
    lea64 .rdi (mkAddr .r14 arMasterSeed32), mov64I .rsi 256, .call "fn_memzero",
    -- Publish (r14 + arOutFront, totalBytes) to ProverShell OutputMode.rawBytesSlice slots!
    lea64 .rcx (mkAddr .r14 arOutFront),
    sub64R .r12 .rcx,
    mov64I .rax ctrlBase,
    st64 (mkAddr .rax proverOutPtrOff) .rcx,
    st64 (mkAddr .rax proverOutLenOff) .r12,

    -- Clean SysV ABI epilogue: wipe per-thread CSPRNG scratch + return rax = 0, rdx = 1
    .label "wk_exit_ok",
    lea64 .rdi (mkAddr .rbp regCsprngH1), mov64I .rsi 192, .call "fn_memzero",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    xor32R .rax .rax,
    mov32I .rdx 1,
    retI,

    -- Fail-closed epilogue (P1-1.A short/zero zkSeed): return status 4 (ProverShell exit 68, 0 bytes stdout!)
    .label "wk_fail_closed",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    mov32I .rax 4,
    mov32I .rdx 1,
    retI ]

private def whirProgramPrefix : List AsmItem :=
  [ .label "cx_init",
    xor32R .rax .rax,
    retI,
    .label "blake2b512_compress_8way_zmm",
    .raw blake2b512_compress_8way_zmm.emitList,
    .label "goldilocks_butterfly_8way_zmm",
    .raw goldilocks_butterfly_8way_zmm.emitList ]

private def whirHelperChunks : List (List AsmItem) :=
  [ fnMemcpy, fnMemzero, fnBitRev, fnGlAdd, fnGlSub, fnGlMul, fnGlPow, fnGlSqPow, fnGlInv,
    fnExt5Add, fnExt5Sub, fnExt5ScaleBase, fnExt5Mul, fnExt5OneMinus, fnHornerExt5,
    fnAddPowWeightTable, fnB2FillVHiAll8, fnB2SplatHAll8, fnB2bCompress1, fnB2bHashBytes,
    fnB2bCompressPairs8Way, fnDeriveLeafSalts8Way, fnB2bHashFixedLen8Way, fnDeriveSubSeed,
    fnCsprngFillBase, fnChalObserve, fnChalObserveTagged, fnChalFlush, fnChalSampleU64,
    fnChalSampleExt5, fnWhirGrindPow8Way, fnBitRevPermute, fnNttDitCore, fnBarrierWait,
    fnNextBarrier, fnBuildMerkleInternalPar, fnEmitWhirOpening, fnFoldCosetLeaf4,
    fnSumcheckRoundPar ]

private def whirWorkerBodyChunks : List (List AsmItem) :=
  [ fnWorkerP1, fnWorkerP2, fnWorkerP3, fnWorkerP4 ]

private def whirProgramDriver : List AsmItem :=
  whirHelperChunks.flatten ++ (.label "cx_worker" :: whirWorkerBodyChunks.flatten)

private def whirProgramItems : List AsmItem :=
  whirProgramPrefix ++ whirProgramDriver

private def noLabel (target : String) (xs : List AsmItem) : Bool :=
  xs.all (fun it => match it with | .label s => s != target | _ => true)

private theorem noLabel_flatten (target : String) (chunks : List (List AsmItem))
    (h : chunks.all (noLabel target) = true) :
    noLabel target chunks.flatten = true := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.flatten_cons, noLabel, List.all_append, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

private theorem lookupLabel_foldl_collectStep_skip (items : List AsmItem) (target : String)
    (hNo : noLabel target items = true) :
    ∀ pos tbl, lookupLabel (items.foldl collectStep (pos, tbl)).2 target = lookupLabel tbl target := by
  induction items with
  | nil => intro _ _; rfl
  | cons it rest ih =>
      intro pos tbl
      simp only [noLabel, List.all_cons, Bool.and_eq_true] at hNo
      cases it with
      | label s =>
          have hne : (s == target) = false := by
            have h1 : (!(s == target)) = true := hNo.1
            simpa using h1
          rw [List.foldl_cons]
          dsimp [collectStep]
          rw [ih hNo.2 pos ((s, pos) :: tbl)]
          simp [lookupLabel, hne]
      | raw bs => exact ih hNo.2 (pos + bs.length) tbl
      | jmp t => exact ih hNo.2 (pos + 5) tbl
      | jcc cc t => exact ih hNo.2 (pos + 6) tbl
      | call t => exact ih hNo.2 (pos + 5) tbl

private def chunkByteSum (xs : List AsmItem) : Nat :=
  (xs.map AsmItem.byteLen).sum

private theorem flatten_byteLen_sum (chunks : List (List AsmItem)) :
    (chunks.flatten.map AsmItem.byteLen).sum = (chunks.map chunkByteSum).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      rw [List.flatten_cons, List.map_append, List.sum_append, ih]
      rfl

private theorem le32Signed_length (v : Int) : (le32Signed v).length = 4 := rfl

private theorem assembleStep_foldl_inv (tbl : List (String × Nat)) (items : List AsmItem) :
    ∀ (pos : Nat) (rev : List (List UInt8)),
      (items.foldl (assembleStep tbl) (pos, rev)).2.reverse.flatten =
        rev.reverse.flatten ++ (items.foldl (assembleStep tbl) (pos, [])).2.reverse.flatten ∧
      ((items.foldl (assembleStep tbl) (pos, rev)).2.reverse.flatten).length =
        rev.reverse.flatten.length + (items.map AsmItem.byteLen).sum := by
  induction items with
  | nil =>
      intro pos rev
      simp
  | cons it rest ih =>
      intro pos rev
      cases it with
      | label s =>
          simpa [assembleStep, AsmItem.byteLen] using ih pos rev
      | raw bs =>
          have h1 := ih (pos + bs.length) (bs :: rev)
          have h2 := ih (pos + bs.length) [bs]
          have hrev1 : (bs :: rev).reverse.flatten = rev.reverse.flatten ++ bs := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([bs] : List (List UInt8)).reverse.flatten = bs := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + bs.length, bs :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + bs.length, [bs])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + bs.length, bs :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (bs.length + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, Nat.add_assoc]
      | jmp t =>
          let ch := 0xE9 :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 5))
          have hch : ch.length = 5 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 5) (ch :: rev)
          have h2 := ih (pos + 5) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 5, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (5 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]
      | jcc cc t =>
          let ch := 0x0F :: (0x80 + cc) :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 6))
          have hch : ch.length = 6 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 6) (ch :: rev)
          have h2 := ih (pos + 6) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 6, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 6, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 6, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (6 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]
      | call t =>
          let ch := 0xE8 :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 5))
          have hch : ch.length = 5 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 5) (ch :: rev)
          have h2 := ih (pos + 5) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 5, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (5 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]

theorem blake2bLeaf_emitList_length :
    blake2b512_compress_8way_zmm.emitList.length = 8880 :=
  blake2b512_compress_8way_zmm_emitList_length

private theorem goldilocksLeaf_emitList_length :
    goldilocks_butterfly_8way_zmm.emitList.length = 572 :=
  goldilocks_butterfly_8way_zmm_emitList_length

private theorem collectStep_fst (items : List AsmItem) :
    ∀ (pos : Nat) (tbl : List (String × Nat)),
      (items.foldl collectStep (pos, tbl)).1 = pos + (items.map AsmItem.byteLen).sum := by
  induction items with
  | nil => intro pos tbl; simp
  | cons it rest ih =>
      intro pos tbl
      cases it with
      | label s => simpa [collectStep, AsmItem.byteLen] using ih pos ((s, pos) :: tbl)
      | raw bs => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + bs.length) tbl
      | jmp t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl
      | jcc cc t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 6) tbl
      | call t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl

private def whirPrefixLabelAcc : Nat × List (String × Nat) :=
  (9455, [("goldilocks_butterfly_8way_zmm", 8883), ("blake2b512_compress_8way_zmm", 3), ("cx_init", 0)])

private theorem whirHelperChunks_sum :
    (whirHelperChunks.map chunkByteSum).sum = 7160 := by
  decide +kernel

private theorem whirWorkerBodyChunks_sum :
    (whirWorkerBodyChunks.map chunkByteSum).sum = 5325 := by
  decide +kernel

private theorem whirDriverHelpers_byteLen_sum :
    (whirHelperChunks.flatten.map AsmItem.byteLen).sum = 7160 := by
  rw [flatten_byteLen_sum, whirHelperChunks_sum]

private theorem whirProgramDriver_byteLen_sum :
    (whirProgramDriver.map AsmItem.byteLen).sum = 12485 := by
  unfold whirProgramDriver
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    flatten_byteLen_sum, flatten_byteLen_sum, whirHelperChunks_sum, whirWorkerBodyChunks_sum]
  rfl

private theorem whirNoLabel_checks :
    whirWorkerBodyChunks.all (noLabel "cx_worker") = true ∧
    whirHelperChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    whirWorkerBodyChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    whirHelperChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true ∧
    whirWorkerBodyChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true := by
  decide +kernel

private theorem collectLabels_whirProgramItems_eq :
    collectLabels whirProgramItems = (whirProgramDriver.foldl collectStep whirPrefixLabelAcc).2 := by
  unfold collectLabels whirProgramItems
  rw [List.foldl_append]
  have hPre : whirProgramPrefix.foldl collectStep (0, []) = whirPrefixLabelAcc := by
    unfold whirProgramPrefix whirPrefixLabelAcc
    have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
    have hRet : retI = .raw [0xC3] := rfl
    simp only [List.foldl_cons, List.foldl_nil, collectStep, AsmItem.byteLen, hInit, hRet,
      List.length_cons, List.length_nil, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length]
  rw [hPre]

private def whirAssembled : List UInt8 × List (String × Nat) :=
  assemble whirProgramItems

/-- Emitted x86-64 `.text` machine code of `cryptix-whir-prover` (pure list). -/
def whirWorkerTextList : List UInt8 := whirAssembled.1

/-- Emitted x86-64 `.text` machine code of `cryptix-whir-prover`. -/
def whirWorkerText : ByteArray := ⟨⟨whirWorkerTextList⟩⟩

/-- Byte offset of `cx_worker` inside `whirWorkerText`. -/
def whirWorkerEntryOff : Nat := lookupLabel whirAssembled.2 "cx_worker"

/-- Byte offset of embedded `blake2b512_compress_8way_zmm` inside `whirWorkerText`. -/
def whirBlake2bLeafOff : Nat := lookupLabel whirAssembled.2 "blake2b512_compress_8way_zmm"

/-- Byte offset of embedded `goldilocks_butterfly_8way_zmm` inside `whirWorkerText`. -/
def whirGoldilocksLeafOff : Nat := lookupLabel whirAssembled.2 "goldilocks_butterfly_8way_zmm"

private theorem assemble_append_fst (pre drv : List AsmItem) :
    ∃ tail : List UInt8,
      (assemble (pre ++ drv)).1 =
        (pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])).2.reverse.flatten ++ tail := by
  unfold assemble
  dsimp only
  rw [List.foldl_append]
  let st0 := pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])
  exact ⟨_, (assembleStep_foldl_inv (collectLabels (pre ++ drv)) drv st0.1 st0.2).1⟩

theorem whirWorkerTextList_decomp :
    ∃ tail : List UInt8,
      whirWorkerTextList =
        [0x31, 0xC0, 0xC3] ++
          blake2b512_compress_8way_zmm.emitList ++
          goldilocks_butterfly_8way_zmm.emitList ++ tail := by
  obtain ⟨tail, hEq⟩ := assemble_append_fst whirProgramPrefix whirProgramDriver
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  refine ⟨tail, ?_⟩
  change (assemble (whirProgramPrefix ++ whirProgramDriver)).1 = _
  rw [hEq]
  simp only [whirProgramPrefix, List.foldl_cons, List.foldl_nil, assembleStep, hInit, hRet,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

theorem whirWorkerTextList_length : whirWorkerTextList.length = 21940 := by
  unfold whirWorkerTextList whirAssembled assemble
  have hInv := (assembleStep_foldl_inv (collectLabels whirProgramItems) whirProgramItems 0 []).2
  rw [hInv]
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  simp only [List.reverse_nil, List.flatten_nil, List.length_nil, Nat.zero_add,
    whirProgramItems, List.map_append, List.sum_append, whirProgramDriver_byteLen_sum,
    whirProgramPrefix, hInit, hRet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    AsmItem.byteLen, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length,
    List.length_cons, List.length_nil]
  decide

private theorem lookupLabel_cons_ne (s target : String) (p : Nat) (t : List (String × Nat))
    (hne : (s == target) = false) :
    lookupLabel ((s, p) :: t) target = lookupLabel t target := by
  simp only [lookupLabel, List.find?, hne]

theorem whirWorkerEntryOff_eq : whirWorkerEntryOff = 16615 := by
  unfold whirWorkerEntryOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "cx_worker" (noLabel_flatten _ _ whirNoLabel_checks.1)]
  have hPos : (whirHelperChunks.flatten.foldl collectStep whirPrefixLabelAcc).1 = 16615 := by
    have h1 := collectStep_fst whirHelperChunks.flatten whirPrefixLabelAcc.1 whirPrefixLabelAcc.2
    rw [whirDriverHelpers_byteLen_sum] at h1
    exact h1
  simp [lookupLabel, hPos]

theorem whirBlake2bLeafOff_eq : whirBlake2bLeafOff = 3 := by
  unfold whirBlake2bLeafOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.1)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.1)]
  rfl

theorem whirGoldilocksLeafOff_eq : whirGoldilocksLeafOff = 8883 := by
  unfold whirGoldilocksLeafOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.2.2)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.2.1)]
  rfl

end Asm

/-! ## Section 6: 64 B `B2M16` Provenance Worker ELF64 Object, `ProverShell` Core (KAT & OS), & `E9 09` Trailer -/

/-- Domain-separated claim descriptor committed via 64 B `B2M16` (`BLAKE2b-512`) as the
worker object's `Provenance.ixir2` root and the `E9 09` trailer's `publicPropertyClaim`. -/
def whirClaimDescriptor : ByteArray :=
  "cryptix/whir-prover/v7-whir-128-zk/ZOOK-MSB-Goldilocks-Fp5-B2B512-AVX512/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for the `cryptix-whir-prover` claim. -/
def whirClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure whirClaimDescriptor

theorem whirClaimRoot_size : whirClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size whirClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note attached to the worker `.o`. -/
def whirWorkerProvenance : ELF.Provenance :=
  .ixir2 ⟨whirClaimRoot.hash, whirClaimRoot_size⟩

/-- `ELF.Input` packaging `whirWorkerText` (`cx_init`, `cx_worker`, `blake2b512_compress_8way_zmm`,
`goldilocks_butterfly_8way_zmm`), strictly read-only `.rodata` (`whirRodata`), and 64 B `B2M16`
`Provenance.ixir2`. -/
def whirWorkerObjInput : ELF.Input :=
  { encoded := {
      text := whirWorkerText
      blockOffsets := #[0, whirWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := whirWorkerProvenance
    rodata := some whirRodata
    rodataExports := [{ name := "cryptix_whir_rodata", offset := 0, size := whirRodata.size }] }

def unwrapWriteK : Except ELF.Error (List UInt8) → List UInt8
  | .ok bs => bs
  | .error _ => []

/-- Raw serialized relocatable ELF64 worker object list (`ELF.writeK whirWorkerObjInput`). -/
def whirWorkerObjList : List UInt8 :=
  unwrapWriteK (ELF.writeK whirWorkerObjInput)

/-- Raw serialized relocatable ELF64 worker object (`ByteArray`). -/
def whirWorkerObjBytes : ByteArray := ⟨⟨whirWorkerObjList⟩⟩

/-- Deterministic KAT seed input (`size = 38 ≥ 32`) for `mode = 1` (`ProverShell` installs
`BLAKE2b-512("ix/v7zk/seedmix\0", s)` with zero OS entropy syscalls). -/
def whirKatSeedInput : ByteArray := "cryptix-whir-prover-v7zk-kat-seed-2026".toUTF8

theorem whirKatSeedInput_ge_32 : minWhirZkSeedBytes ≤ whirKatSeedInput.size := by decide

/-- Exact 64-byte seed installed by `ProverShell` in KAT mode (`mode = 1`). -/
def whirKatMixedSeed64 : ByteArray :=
  deriveProverSeedBytes (some whirKatSeedInput) ByteArray.empty ByteArray.empty

/-- Exact explicit 32-byte `zkSeed` consumed by `cx_worker` in KAT mode (`size = 32`),
passed directly to `Cryptix.CertiWHIR.Prover.proveZkMultiChecked` for 0-bit-diff parity! -/
def whirKatSeed32 : ByteArray :=
  whirKatMixedSeed64.extract 0 32

theorem whirKatSeed32_size : whirKatSeed32.size = 32 := by
  unfold whirKatSeed32 whirKatMixedSeed64
  simp only [ByteArray.size_extract, deriveProverSeedBytes_size]
  decide

/-- `ProverShellConfig` for `cryptix-whir-prover` (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live pre-seccomp `AT_RANDOM || getrandom` `mode = 0`):
4 max threads × (64 KiB stack + 128 KiB heap) + 2 MiB `MADV_HUGEPAGE` shared arena +
`OutputMode.rawBytesSlice` raw binary `stdout`. -/
def whirProverConfig (katMode : Bool) : ProverShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 131072 }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 64
    outputMode := .rawBytesSlice
    deterministicSeed? := if katMode then some whirKatSeedInput else none }

theorem whirProverConfig_check (katMode : Bool) : (whirProverConfig katMode).check = true := by
  cases katMode <;> decide

/-- `ProverShell.ProverInput` (`arity = 4`: `<nThreads> <zkFlag> <zkSeedBytes>`). -/
def whirProverInput (katMode : Bool) : ProverInput :=
  { object := whirWorkerObjBytes
    root := "cx_worker"
    arity := 4
    reduce := .sum
    config := whirProverConfig katMode
    sharedInput := none }

/-- Mode `0x04` ISA feature mask: AVX-512F integer crypto (`bit 3 = 0x08`). -/
def whirIsaFeatureMask : UInt64 := 0x0000_0000_0000_0008

/-- Seccomp allowed syscall bitmask (`write=1, madvise=28, clone=56, exit=60, futex=202, exit_group=231`). -/
def whirAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Construct the unified `E9 09 [0x00, 0x06]` (`fpContract = .noHwFp = 0x00`, `seccompEnabled = true`)
certificate binding `B2M16(zeroShdr(coreBytes))` and `whirClaimRoot`. -/
def mkWhirUnifiedCert (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := whirClaimRoot
      isaFeatureMask := whirIsaFeatureMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat (whirProverConfig true).layout.stack
        seccompEnabled := true
        allowedSyscallMask := whirAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkWhirUnifiedCert_wf (coreBytes : ByteArray) :
    (mkWhirUnifiedCert coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, whirClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Proof-carrying emitted standalone zero-Rust static x86-64 `cryptix-whir-prover`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedWhirProverElf (katMode : Bool) where
  workerCert : ELF.Certified whirWorkerObjInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (whirProverInput katMode)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkWhirUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and certify the standalone zero-Rust static x86-64 `cryptix-whir-prover`
`ELF64 || E9 09 [0x00, 0x06]` executable (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live OS-entropy `AT_RANDOM || getrandom` `mode = 0`)! -/
def emitWhirProverElf (katMode : Bool) : Except String (EmittedWhirProverElf katMode) := do
  let workerCert ← (ELF.writeChecked whirWorkerObjInput).mapError fun _ => "ELF.writeChecked failed"
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked (whirProverInput katMode)).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkWhirUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        workerCert, proverCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-- Checked KAT emitter enforcing `P1-1.A` `zkSeed.size ≥ 32` fail-closed before emitting a
custom-seeded standalone `cryptix-whir-prover` `ELF64 || E9 09` executable! -/
def emitWhirProverElfWithSeed (zkSeed : ByteArray) : Except String (ByteArray × ByteArray) := do
  let validSeed ← validateWhirZkSeed zkSeed
  let cfg : ProverShellConfig :=
    { whirProverConfig true with deterministicSeed? := some validSeed }
  let inp : ProverInput :=
    { whirProverInput true with config := cfg }
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked inp).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let e909Bytes := encodeUnifiedV1 (mkWhirUnifiedCert coreBytes)
  match Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElf => .ok (fullElf, (deriveProverSeedBytes (some validSeed) ByteArray.empty ByteArray.empty).extract 0 32)


end IxCC.X86.Exe.Thread.WhirProverElf
