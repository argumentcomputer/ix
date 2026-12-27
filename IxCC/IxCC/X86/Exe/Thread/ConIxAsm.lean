/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Bootstrap.A1Compiler
import IxCC.Ixon.Merkle
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.Exe.Thread.ConIxShell

/-!
# `IxCC.X86.Exe.Thread.ConIxAsm`: AVX-512 `B2M16`/`MerkleV1` Assembler, Adapter & 7-Root Linker

Sections 5–6 factored out of `ConIxNativeElf` (builds in parallel with `ConIxShellProof`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.ConIxNativeElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.Verifiers.ConIxVerify
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf

/-! ## Section 5: Integer-Only x86-64 Assembler, AVX-512 `B2M16` + `128 B` `MerkleV1` `.ixe` v6 Authenticator & Dual-Ingress Adapter -/

section Asm

private inductive CAsmItem where
  | raw (bs : List UInt8)
  | label (name : String)
  | jmp (target : String)
  | jcc (cc : UInt8) (target : String)
  | call (target : String)
  | callAbs (targetOff : Nat)

private def CAsmItem.byteLen : CAsmItem → Nat
  | .raw bs => bs.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5
  | .callAbs _ => 5

private def cLe32Signed (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 32 : Int)).toNat
  [UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256),
   UInt8.ofNat ((u / 65536) % 256), UInt8.ofNat ((u / 16777216) % 256)]

private def cCollectStep (acc : Nat × List (String × Nat)) (it : CAsmItem) : Nat × List (String × Nat) :=
  match it with
  | .label s => (acc.1, (s, acc.1) :: acc.2)
  | _ => (acc.1 + it.byteLen, acc.2)

private def cLookupLabel (tbl : List (String × Nat)) (name : String) : Nat :=
  match tbl.find? (fun p => p.1 == name) with
  | some (_, off) => off
  | none => 0

private def cAssembleStep (tbl : List (String × Nat)) (st : Nat × List (List UInt8)) (it : CAsmItem) :
    Nat × List (List UInt8) :=
  let pos := st.1
  match it with
  | .label _ => st
  | .raw bs => (pos + bs.length, bs :: st.2)
  | .jmp t =>
      let next := pos + 5
      (next, (0xE9 :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .jcc cc t =>
      let next := pos + 6
      (next, (0x0F :: (0x80 + cc) :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .call t =>
      let next := pos + 5
      (next, (0xE8 :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .callAbs tgt =>
      let next := pos + 5
      (next, (0xE8 :: cLe32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)

private def cAssembleAt (baseOff : Nat) (items : List CAsmItem) : List UInt8 × List (String × Nat) :=
  let tbl := (items.foldl cCollectStep (baseOff, [])).2
  let (_, revChunks) := items.foldl (cAssembleStep tbl) (baseOff, [])
  (revChunks.reverse.flatten, tbl)

private def cOp (o : Op) (args : List Arg) : CAsmItem := .raw (Encode.encodeList o args)
private def cIns : IxCC.X86.Instr → CAsmItem
  | .op o args => cOp o args
  | _ => .raw []

private def cAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def mov64U (r : GPR) (v : UInt64) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 r (.imm v))
private def mov32I (r : GPR) (v : UInt32) : CAsmItem := cIns (IxCC.X86.Instr.mov .w32 r (.imm v.toUInt64))
private def mov64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 d (.reg s))
private def ld64 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w8 d a)
private def st64 (a : MemAddr) (s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.store .w8 a s)
private def lea64 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.lea d a)
private def add64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .add .w64 d (.reg s))
private def sub64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .sub .w64 d (.reg s))
private def and64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .and .w64 d (.reg s))
private def or64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .or .w64 d (.reg s))
private def xor64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .xor .w64 d (.reg s))
private def xor32R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .xor .w32 d (.reg s))
private def add64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .add .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .sub .w64 d (.imm (Int32.ofInt v).toUInt32))
private def and64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .and .w64 d (.imm (Int32.ofInt v).toUInt32))
private def or64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .or .w64 d (.imm (Int32.ofInt v).toUInt32))
private def shl64I (d : GPR) (n : Nat) : CAsmItem := cOp { mn := .shl, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shr64I (d : GPR) (n : Nat) : CAsmItem := cOp { mn := .shr, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def cmp64R (l r : GPR) : CAsmItem := cOp { mn := .cmp, w := .w64, form := .MR } [.reg l, .reg r]
private def cmp32R (l r : GPR) : CAsmItem := cOp { mn := .cmp, w := .w32, form := .MR } [.reg l, .reg r]
private def cmp64I (l : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w64 (.reg l) (Int64.ofInt v).toUInt64))
private def test64R (l r : GPR) : CAsmItem := cOp { mn := .test, w := .w64, form := .MR } [.reg l, .reg r]
private def pushR (r : GPR) : CAsmItem := cIns (IxCC.X86.Instr.push r)
private def popR (r : GPR) : CAsmItem := cIns (IxCC.X86.Instr.pop r)
private def retI : CAsmItem := cOp Op.retZO []

private def ccB  : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE  : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA  : UInt8 := 0x07

/-! ### Phase-A Scratch Layout (rooted at `rbp = cfg.base.regionStart 0`, 64-byte aligned)
- `+0x0000` (`1024 B`): `scB2V` (`16 × 64 B` transposed working state vectors)
- `+0x0400` (`1024 B`): `scB2M` (`16 × 64 B` transposed message vectors)
- `+0x0800` (`512 B`):  `scB2Out8` (`8 × 64 B` unpacked 8-way leaf digests)
- `+0x0A00` (`128 B`):  `scB2Blk` (`128 B` zero-padded tail block / footerCore||storedRoot staging)
- `+0x0A80` (`4096 B`): `scB2CvStack` (`64 × 64 B` exact `leftSplit` / `MerkleV1` carry stack)
- `+0x1A80` (`64 B`):   `scB2RootOut` (`64 B` computed `B2M16` digest)
- `+0x1AC0` (`8 B`):    `scB2Depth` (current CV stack depth)
- `+0x1B00` (`64 B`):   `scMrkZero` (`64 B` zeroAddress sentinel for `MerkleV1` odd padding)
- `+0x1B40` (`64 B`):   `scMrkRootOut` (`64 B` computed `MerkleV1` root)
- `+0x1B80` (`64 B`):   `scMrkCur` (`64 B` scratch CV for `MerkleV1` streaming collapse)
- `+0x1BC0` (`64 B`):   `scFooterMsg` (`88 B` `footerCore[24] || storedRoot[64]` fits in `0x1BC0..0x1C40`)
- `+0x2000` (rest):     `scWordsCell` (immortal boxed `Array UInt32` chunk staging cell)
-/

private def scB2V        : Nat := 0x0000
private def scB2M        : Nat := 0x0400
private def scB2Out8     : Nat := 0x0800
private def scB2Blk      : Nat := 0x0A00
private def scB2CvStack  : Nat := 0x0A80
private def scB2RootOut  : Nat := 0x1A80
private def scB2Depth    : Nat := 0x1AC0
private def scMrkZero    : Nat := 0x1B00
private def scMrkRootOut : Nat := 0x1B40
private def scMrkCur     : Nat := 0x1B80
private def scFooterMsg  : Nat := 0x1BC0
private def scWordsCell  : Nat := 0x2000

private def emitSplatVRow (rowIdx : Nat) : List CAsmItem :=
  let base := scB2V + rowIdx * 64
  (List.range 8).map fun l => st64 (cAddr .rbp (base + l * 8)) .rax

private def fnB2mFillVHi : List CAsmItem :=
  [ .label "fn_b2m_fill_vhi",
    mov64U .rax iv.w0 ] ++ emitSplatVRow 8 ++
  [ mov64U .rax iv.w1 ] ++ emitSplatVRow 9 ++
  [ mov64U .rax iv.w2 ] ++ emitSplatVRow 10 ++
  [ mov64U .rax iv.w3 ] ++ emitSplatVRow 11 ++
  [ mov64U .rax iv.w4, xor64R .rax .rdi ] ++ emitSplatVRow 12 ++
  [ mov64U .rax iv.w5 ] ++ emitSplatVRow 13 ++
  [ mov64U .rax iv.w6,
    test64R .rsi .rsi,
    .jcc ccE "fn_b2fv_not_last",
    mov64U .rcx 0xFFFFFFFFFFFFFFFF,
    xor64R .rax .rcx,
    .label "fn_b2fv_not_last" ] ++ emitSplatVRow 14 ++
  [ mov64U .rax iv.w7 ] ++ emitSplatVRow 15 ++
  [ retI ]

private def fnB2mFillVHiLane0 : List CAsmItem :=
  [ .label "fn_b2m_fill_vhi_lane0",
    mov64U .rax iv.w0, st64 (cAddr .rbp (scB2V + 8 * 64)) .rax,
    mov64U .rax iv.w1, st64 (cAddr .rbp (scB2V + 9 * 64)) .rax,
    mov64U .rax iv.w2, st64 (cAddr .rbp (scB2V + 10 * 64)) .rax,
    mov64U .rax iv.w3, st64 (cAddr .rbp (scB2V + 11 * 64)) .rax,
    mov64U .rax iv.w4, xor64R .rax .rdi, st64 (cAddr .rbp (scB2V + 12 * 64)) .rax,
    mov64U .rax iv.w5, st64 (cAddr .rbp (scB2V + 13 * 64)) .rax,
    mov64U .rax iv.w6,
    test64R .rsi .rsi,
    .jcc ccE "fn_b2fv0_not_last",
    mov64U .rcx 0xFFFFFFFFFFFFFFFF,
    xor64R .rax .rcx,
    .label "fn_b2fv0_not_last",
    st64 (cAddr .rbp (scB2V + 14 * 64)) .rax,
    mov64U .rax iv.w7, st64 (cAddr .rbp (scB2V + 15 * 64)) .rax,
    retI ]

private def fnB2mHash8Leaves (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_8leaves",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    mov64U .rax b2mLeafBaseH.w0 ] ++ emitSplatVRow 0 ++
  [ mov64U .rax b2mLeafBaseH.w1 ] ++ emitSplatVRow 1 ++
  [ mov64U .rax b2mLeafBaseH.w2 ] ++ emitSplatVRow 2 ++
  [ mov64U .rax b2mLeafBaseH.w3 ] ++ emitSplatVRow 3 ++
  [ mov64U .rcx b2mLeafBaseH.w4,
    xor32R .r8 .r8,
    .label "fn_b2h8_w4",
    cmp64I .r8 8, .jcc ccAE "fn_b2h8_w5",
    mov64R .rax .r12, add64R .rax .r8, xor64R .rax .rcx,
    st64 (cAddr .rbp (scB2V + 4 * 64) (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_w4",
    .label "fn_b2h8_w5",
    mov64U .rax (b2mLeafBaseH.w5 ^^^ 16384) ] ++ emitSplatVRow 5 ++
  [ mov64U .rax b2mLeafBaseH.w6 ] ++ emitSplatVRow 6 ++
  [ mov64U .rax b2mLeafBaseH.w7 ] ++ emitSplatVRow 7 ++
  [ xor32R .r14 .r14,
    .label "fn_b2h8_blk",
    cmp64I .r14 128, .jcc ccAE "fn_b2h8_unpack",
    mov64R .r15 .r14, shl64I .r15 7,
    xor32R .rcx .rcx,
    .label "fn_b2h8_tr_l",
    cmp64I .rcx 8, .jcc ccAE "fn_b2h8_comp",
    mov64R .rdi .rcx, shl64I .rdi 14, add64R .rdi .rbx, add64R .rdi .r15,
    xor32R .r8 .r8,
    .label "fn_b2h8_tr_w",
    cmp64I .r8 16, .jcc ccAE "fn_b2h8_tr_ln",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2M (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_tr_w",
    .label "fn_b2h8_tr_ln",
    add64I .rcx 1, .jmp "fn_b2h8_tr_l",
    .label "fn_b2h8_comp",
    mov64R .rdi .r15, add64I .rdi 128,
    xor32R .rsi .rsi,
    cmp64I .r14 127, .jcc ccNE "fn_b2h8_fhi",
    mov64I .rsi 1,
    .label "fn_b2h8_fhi",
    .call "fn_b2m_fill_vhi",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    add64I .r14 1, .jmp "fn_b2h8_blk",
    .label "fn_b2h8_unpack",
    xor32R .rcx .rcx,
    .label "fn_b2h8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_b2h8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r13,
    xor32R .r8 .r8,
    .label "fn_b2h8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_b2h8_uln",
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2V (some .r9) .one),
    ld64 .rax (cAddr .r10 0 (some .rcx) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_uw",
    .label "fn_b2h8_uln",
    add64I .rcx 1, .jmp "fn_b2h8_ul",
    .label "fn_b2h8_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2mHashLeaf1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_leaf_1",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .r8,
    mov64U .rax b2mLeafBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w4, xor64R .rax .rdx, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    shl64I .rcx 32, or64R .rcx .r12,
    mov64U .rax b2mLeafBaseH.w5, xor64R .rax .rcx, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    test64R .r12 .r12, .jcc ccNE "fn_b2l1_nz",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_b2l1_z",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_zcomp",
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_z",
    .label "fn_b2l1_zcomp",
    xor32R .rdi .rdi, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff, .jmp "fn_b2l1_out",
    .label "fn_b2l1_nz",
    xor32R .r14 .r14,
    .label "fn_b2l1_loop",
    mov64R .r15 .r12, sub64R .r15 .r14,
    cmp64I .r15 128, .jcc ccBE "fn_b2l1_last",
    lea64 .rdi (cAddr .rbx 0 (some .r14) .one),
    xor32R .r8 .r8,
    .label "fn_b2l1_ld",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_fcomp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_ld",
    .label "fn_b2l1_fcomp",
    add64I .r14 128, mov64R .rdi .r14, xor32R .rsi .rsi, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff, .jmp "fn_b2l1_loop",
    .label "fn_b2l1_last",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_b2l1_zblk",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_cp",
    st64 (cAddr .rbp scB2Blk (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2l1_zblk",
    .label "fn_b2l1_cp",
    lea64 .rdi (cAddr .rbx 0 (some .r14) .one),
    xor32R .r8 .r8,
    .label "fn_b2l1_cploop",
    cmp64R .r8 .r15, .jcc ccAE "fn_b2l1_lml",
    ld8 .rax (cAddr .rdi 0 (some .r8) .one),
    st8 (cAddr .rbp scB2Blk (some .r8) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_cploop",
    .label "fn_b2l1_lml",
    xor32R .r8 .r8,
    .label "fn_b2l1_lmlloop",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_lcomp",
    ld64 .rax (cAddr .rbp scB2Blk (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_lmlloop",
    .label "fn_b2l1_lcomp",
    mov64R .rdi .r12, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    .label "fn_b2l1_out",
    xor32R .r8 .r8,
    .label "fn_b2l1_ol",
    cmp64I .r8 8, .jcc ccAE "fn_b2l1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2l1_ol",
    .label "fn_b2l1_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2mHashNode1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_node_1",
    pushR .rbx, mov64R .rbx .rcx,
    mov64U .rax b2mNodeBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w4, xor64R .rax .rdx, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8,
    .label "fn_b2n1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_b2n1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    ld64 .rax (cAddr .rsi 0 (some .r8) .eight),
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2n1_ld",
    .label "fn_b2n1_comp",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_b2n1_out",
    cmp64I .r8 8, .jcc ccAE "fn_b2n1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2n1_out",
    .label "fn_b2n1_done",
    popR .rbx, retI ]

private def fnB2mPushCv : List CAsmItem :=
  [ .label "fn_b2m_push_cv",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, ld64 .r13 (cAddr .rbp scB2Depth),
    mov64R .rax .r13, shl64I .rax 6,
    lea64 .rcx (cAddr .rbp scB2CvStack (some .rax) .one),
    xor32R .r8 .r8,
    .label "fn_b2pc_cp",
    cmp64I .r8 8, .jcc ccAE "fn_b2pc_inc",
    ld64 .r9 (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .rcx 0 (some .r8) .eight) .r9,
    add64I .r8 1, .jmp "fn_b2pc_cp",
    .label "fn_b2pc_inc",
    add64I .r13 1, add64I .rbx 1,
    cmp64R .rbx .r12, .jcc ccAE "fn_b2pc_final",
    .label "fn_b2pc_mid",
    mov64R .rax .rbx, and64I .rax 1, test64R .rax .rax, .jcc ccNE "fn_b2pc_done",
    sub64I .r13 1,
    mov64R .rsi .r13, shl64I .rsi 6, lea64 .rsi (cAddr .rbp scB2CvStack (some .rsi) .one),
    mov64R .rdi .r13, sub64I .rdi 1, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .rdx .rdx, mov64R .rcx .rdi, .call "fn_b2m_hash_node_1",
    shr64I .rbx 1, .jmp "fn_b2pc_mid",
    .label "fn_b2pc_final",
    cmp64I .r13 1, .jcc ccBE "fn_b2pc_done",
    xor32R .rdx .rdx,
    cmp64I .r13 2, .jcc ccNE "fn_b2pc_fmerge",
    mov64I .rdx 1,
    .label "fn_b2pc_fmerge",
    sub64I .r13 1,
    mov64R .rsi .r13, shl64I .rsi 6, lea64 .rsi (cAddr .rbp scB2CvStack (some .rsi) .one),
    mov64R .rdi .r13, sub64I .rdi 1, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    mov64R .rcx .rdi, .call "fn_b2m_hash_node_1", .jmp "fn_b2pc_final",
    .label "fn_b2pc_done",
    st64 (cAddr .rbp scB2Depth) .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2m16Root : List CAsmItem :=
  [ .label "fn_b2m16_root",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    mov64I .r14 1, test64R .r12 .r12, .jcc ccE "fn_b2r_init",
    mov64R .r14 .r12, add64I .r14 16383, shr64I .r14 14,
    .label "fn_b2r_init",
    xor32R .rax .rax, st64 (cAddr .rbp scB2Depth) .rax, xor32R .r15 .r15,
    .label "fn_b2r_8loop",
    mov64R .rax .r15, add64I .rax 8, shl64I .rax 14, cmp64R .rax .r12, .jcc ccA "fn_b2r_tail",
    mov64R .rdi .r15, shl64I .rdi 14, add64R .rdi .rbx,
    mov64R .rsi .r15, lea64 .rdx (cAddr .rbp scB2Out8),
    .call "fn_b2m_hash_8leaves",
    pushR .rbx, sub64I .rsp 8, xor32R .rbx .rbx,
    .label "fn_b2r_8push",
    cmp64I .rbx 8, .jcc ccAE "fn_b2r_8next",
    mov64R .rdi .rbx, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2Out8 (some .rdi) .one),
    mov64R .rsi .r15, add64R .rsi .rbx, mov64R .rdx .r14, .call "fn_b2m_push_cv",
    add64I .rbx 1, .jmp "fn_b2r_8push",
    .label "fn_b2r_8next",
    add64I .rsp 8, popR .rbx, add64I .r15 8, .jmp "fn_b2r_8loop",
    .label "fn_b2r_tail",
    cmp64R .r15 .r14, .jcc ccAE "fn_b2r_finish",
    mov64R .rax .r15, shl64I .rax 14, lea64 .rdi (cAddr .rbx 0 (some .rax) .one),
    xor32R .rsi .rsi, test64R .r12 .r12, .jcc ccE "fn_b2r_tlen_ok",
    mov64R .rsi .r12, sub64R .rsi .rax, cmp64I .rsi 16384, .jcc ccBE "fn_b2r_tlen_ok",
    mov64I .rsi 16384,
    .label "fn_b2r_tlen_ok",
    mov64R .rdx .r15, xor32R .rcx .rcx,
    cmp64I .r14 1, .jcc ccNE "fn_b2r_tcall",
    mov64I .rcx 1,
    .label "fn_b2r_tcall",
    lea64 .r8 (cAddr .rbp scB2Out8), .call "fn_b2m_hash_leaf_1",
    lea64 .rdi (cAddr .rbp scB2Out8), mov64R .rsi .r15, mov64R .rdx .r14, .call "fn_b2m_push_cv",
    add64I .r15 1, .jmp "fn_b2r_tail",
    .label "fn_b2r_finish",
    xor32R .r8 .r8,
    .label "fn_b2r_out",
    cmp64I .r8 8, .jcc ccAE "fn_b2r_done",
    ld64 .rax (cAddr .rbp scB2CvStack (some .r8) .eight),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2r_out",
    .label "fn_b2r_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-! ### Certified AVX-512 Single-Block `128 B` `MerkleV1` Engine (`O(log N)` Carry Stack)

Matches `IxCC.Ixon.Merkle.rootCanonical` bit-for-bit using verbatim `blake2b512_compress_8way_zmm`:
- `fn_mrk_leaf_1(rdi = addr64Ptr, rsi = out64Ptr)`: `BLAKE2b-512("ix/mrk/leaf/v1\0\0", addr[64])`
- `fn_mrk_leaf_8(rdi = addrs8Ptr, rsi = out8Ptr)`: 8 leaves in parallel in AVX-512 `zmm0..zmm31`!
- `fn_mrk_node_1(rdi = left64, rsi = right64, rdx = out64)`: `BLAKE2b-512("ix/mrk/node/v1\0\0", left||right)`
- `fn_mrk_push(rdi = leaf64Ptr, rsi = leafIdx)`: merges into `scB2CvStack[0..63]` along trailing 1-bits of `leafIdx`
- `fn_merklev1_root(rdi = addrsPtr, rsi = count, rdx = out64Ptr)`: exact canonical `MerkleV1` root for all `count ≥ 0`! -/

private def fnMrkLeaf1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_leaf_1",
    pushR .rbx, mov64R .rbx .rsi,
    mov64U .rax mrkLeafBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w4, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8, xor32R .rcx .rcx,
    .label "fn_ml1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_ml1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rcx,
    add64I .r8 1, .jmp "fn_ml1_ld",
    .label "fn_ml1_comp",
    mov64I .rdi 64, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_ml1_out",
    cmp64I .r8 8, .jcc ccAE "fn_ml1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_ml1_out",
    .label "fn_ml1_done",
    popR .rbx, retI ]

private def fnMrkLeaf8 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_leaf_8",
    pushR .rbx, pushR .r12,
    mov64R .rbx .rdi, mov64R .r12 .rsi,
    mov64U .rax mrkLeafBaseH.w0 ] ++ emitSplatVRow 0 ++
  [ mov64U .rax mrkLeafBaseH.w1 ] ++ emitSplatVRow 1 ++
  [ mov64U .rax mrkLeafBaseH.w2 ] ++ emitSplatVRow 2 ++
  [ mov64U .rax mrkLeafBaseH.w3 ] ++ emitSplatVRow 3 ++
  [ mov64U .rax mrkLeafBaseH.w4 ] ++ emitSplatVRow 4 ++
  [ mov64U .rax mrkLeafBaseH.w5 ] ++ emitSplatVRow 5 ++
  [ mov64U .rax mrkLeafBaseH.w6 ] ++ emitSplatVRow 6 ++
  [ mov64U .rax mrkLeafBaseH.w7 ] ++ emitSplatVRow 7 ++
  [ xor32R .rcx .rcx,
    .label "fn_ml8_tr_l",
    cmp64I .rcx 8, .jcc ccAE "fn_ml8_comp",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .rbx,
    xor32R .r8 .r8, xor32R .r11 .r11,
    .label "fn_ml8_tr_w",
    cmp64I .r8 8, .jcc ccAE "fn_ml8_tr_ln",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2M (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .rax,
    lea64 .r10 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .r11,
    add64I .r8 1, .jmp "fn_ml8_tr_w",
    .label "fn_ml8_tr_ln",
    add64I .rcx 1, .jmp "fn_ml8_tr_l",
    .label "fn_ml8_comp",
    mov64I .rdi 64, mov64I .rsi 1, .call "fn_b2m_fill_vhi",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .rcx .rcx,
    .label "fn_ml8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_ml8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_ml8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_ml8_uln",
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2V (some .r9) .one),
    ld64 .rax (cAddr .r10 0 (some .rcx) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_ml8_uw",
    .label "fn_ml8_uln",
    add64I .rcx 1, .jmp "fn_ml8_ul",
    .label "fn_ml8_done",
    popR .r12, popR .rbx, retI ]

private def fnMrkNode1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_node_1",
    pushR .rbx, mov64R .rbx .rdx,
    mov64U .rax mrkNodeBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w4, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8,
    .label "fn_mn1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_mn1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    ld64 .rax (cAddr .rsi 0 (some .r8) .eight),
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_mn1_ld",
    .label "fn_mn1_comp",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_mn1_out",
    cmp64I .r8 8, .jcc ccAE "fn_mn1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mn1_out",
    .label "fn_mn1_done",
    popR .rbx, retI ]

/-- `fn_mrk_push(rdi = leaf64Ptr, rsi = leafIdx)`: binary-carry-stack push into `scB2CvStack[0..63]`. -/
private def fnMrkPush : List CAsmItem :=
  [ .label "fn_mrk_push",
    pushR .rbx, pushR .r12,
    mov64R .rbx .rsi,               -- rbx = remIdx
    xor32R .r12 .r12,               -- r12 = height h = 0
    -- Copy leaf64 into scMrkCur
    xor32R .r8 .r8,
    .label "fn_mp_cp",
    cmp64I .r8 8, .jcc ccAE "fn_mp_loop",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .rbp scMrkCur (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mp_cp",
    -- While (rbx & 1) == 1: scMrkCur = nodeHashV1(scB2CvStack[h], scMrkCur); rbx >>= 1; h++
    .label "fn_mp_loop",
    mov64R .rax .rbx, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_mp_store",
    mov64R .rdi .r12, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    shr64I .rbx 1, add64I .r12 1, .jmp "fn_mp_loop",
    -- Store scMrkCur into scB2CvStack[h]
    .label "fn_mp_store",
    mov64R .rdi .r12, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_mp_st",
    cmp64I .r8 8, .jcc ccAE "fn_mp_done",
    ld64 .rax (cAddr .rbp scMrkCur (some .r8) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mp_st",
    .label "fn_mp_done",
    popR .r12, popR .rbx, retI ]

/-- `fn_merklev1_root(rdi = addrsPtr, rsi = count, rdx = out64Ptr)`:
computes exact wire-identical `IxCC.Ixon.Merkle.rootCanonical` over `count` strictly-ascending
64-byte addresses in `O(log count)` space using 8-way AVX-512 leaf hashing! -/
private def fnMerkleV1Root : List CAsmItem :=
  [ .label "fn_merklev1_root",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi,               -- addrsPtr
    mov64R .r12 .rsi,               -- count
    mov64R .r13 .rdx,               -- out64Ptr
    -- Zero scMrkZero[0..64)
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_mv1_z",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_chk0",
    st64 (cAddr .rbp scMrkZero (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_z",
    -- count == 0 => zeroAddress
    .label "fn_mv1_chk0",
    test64R .r12 .r12, .jcc ccNE "fn_mv1_chk1",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_mv1_out0",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_done",
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_out0",
    -- count == 1 => leafHashV1(addrs[0])
    .label "fn_mv1_chk1",
    cmp64I .r12 1, .jcc ccNE "fn_mv1_multi",
    mov64R .rdi .rbx, mov64R .rsi .r13, .call "fn_mrk_leaf_1",
    .jmp "fn_mv1_done",
    -- count >= 2: 8-way AVX-512 leaf loop + tail leaf loop + O(log N) binary-carry collapse
    .label "fn_mv1_multi",
    xor32R .r14 .r14,               -- r14 = i = 0
    .label "fn_mv1_8loop",
    mov64R .rax .r14, add64I .rax 8, cmp64R .rax .r12, .jcc ccA "fn_mv1_tail",
    mov64R .rdi .r14, shl64I .rdi 6, add64R .rdi .rbx,
    lea64 .rsi (cAddr .rbp scB2Out8),
    .call "fn_mrk_leaf_8",
    xor32R .r15 .r15,
    .label "fn_mv1_8push",
    cmp64I .r15 8, .jcc ccAE "fn_mv1_8next",
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2Out8 (some .rdi) .one),
    mov64R .rsi .r14, add64R .rsi .r15,
    .call "fn_mrk_push",
    add64I .r15 1, .jmp "fn_mv1_8push",
    .label "fn_mv1_8next",
    add64I .r14 8, .jmp "fn_mv1_8loop",
    .label "fn_mv1_tail",
    cmp64R .r14 .r12, .jcc ccAE "fn_mv1_collapse",
    mov64R .rdi .r14, shl64I .rdi 6, add64R .rdi .rbx,
    lea64 .rsi (cAddr .rbp scB2Out8),
    .call "fn_mrk_leaf_1",
    lea64 .rdi (cAddr .rbp scB2Out8), mov64R .rsi .r14, .call "fn_mrk_push",
    add64I .r14 1, .jmp "fn_mv1_tail",
    -- Collapse carry stack matching IxCC.Ixon.Merkle.buildTree (odd node paired with scMrkZero)
    .label "fn_mv1_collapse",
    mov64R .r14 .r12,               -- r14 = rem = count
    xor32R .r15 .r15,               -- r15 = h = 0
    xor32R .rbx .rbx,               -- rbx = hasCur (0 or 1)
    .label "fn_mv1_cloop",
    cmp64I .r14 1, .jcc ccE "fn_mv1_ctop",
    mov64R .rax .r14, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_mv1_cbit0",
    -- bit h == 1 and rem > 1
    test64R .rbx .rbx, .jcc ccNE "fn_mv1_c1_has",
    -- first occupied bit: cur = nodeHashV1(stack[h], zeroAddress), hasCur = 1
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkZero),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    mov64I .rbx 1, .jmp "fn_mv1_cnext",
    .label "fn_mv1_c1_has",
    -- merge stack[h] (left) with cur (right)
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    .jmp "fn_mv1_cnext",
    .label "fn_mv1_cbit0",
    test64R .rbx .rbx, .jcc ccE "fn_mv1_cnext",
    -- bit h == 0 with active cur: cur = nodeHashV1(cur, zeroAddress)
    lea64 .rdi (cAddr .rbp scMrkCur),
    lea64 .rsi (cAddr .rbp scMrkZero),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    .label "fn_mv1_cnext",
    shr64I .r14 1, add64I .r15 1, .jmp "fn_mv1_cloop",
    -- rem == 1 (highest set bit h)
    .label "fn_mv1_ctop",
    test64R .rbx .rbx, .jcc ccNE "fn_mv1_ctop_merge",
    -- Exact power of 2: root is stack[h] verbatim!
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_mv1_cp_top",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_done",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_cp_top",
    .label "fn_mv1_ctop_merge",
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    mov64R .rdx .r13,
    .call "fn_mrk_node_1",
    .label "fn_mv1_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-- `fn_verify_ixe_v6(rdi = bufPtr, rsi = byteLen)`:
verifies the complete `Ix 0.6` `.ixe` v6 container (`IxeContainerV6.verifyAndReadHeader`)
via certified AVX-512 `blake2b512_compress_8way_zmm`:
1. Prefix `[0xE9, 0x00, 0x00, 0x06]`, `reserved == 0`;
2. Footer `tagMirror == [0xE9, 0x00, 0x00, 0x06]`, `footerRes == 0`, `flagsMirror == flags`,
   `dirOff % 64 == 0`, `dirLen == 72 + nSecs * 64`, `dirPad == 0`;
3. `B2M16(footerCore[24] || storedRoot[64])[0..32) == footerDigest32`;
4. Every `§D` `DirEntry64`: `off % 64 == 0`, in-bounds, `B2M16(section)[0..32) == b2m16Prefix32`;
5. `§2i` (`id == 0x12`): strictly ascending 64 B `Addr64`s AND `MerkleV1(§2i.addrs) == storedRoot[64]`!
Returns `rax = 0` on full authentication, `rax = 1` on any 1-bit tamper or framing violation. -/
private def fnVerifyIxeV6 : List CAsmItem :=
  [ .label "fn_verify_ixe_v6",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 40,                 -- 5 pushes (40) + 40 + ret (8) = 88 -> wait: 5*8=40 + ret 8 = 48 (16-aligned!); sub 48 keeps 16-aligned!
    sub64I .rsp 8,                  -- total stack frame = 48 B (16 B aligned!)
    -- Stack locals:
    --   [rsp+0]  = bufPtr (rdi)
    --   [rsp+8]  = dirOff
    --   [rsp+16] = nSecs
    --   [rsp+24] = storedRootPtr (bufPtr + dirOff + 8)
    --   [rsp+32] = constsIdxPtr (0 if absent)
    --   [rsp+40] = constsIdxCount (0 if absent)
    st64 (cAddr .rsp 0) .rdi,
    xor32R .rax .rax,
    st64 (cAddr .rsp 32) .rax,
    st64 (cAddr .rsp 40) .rax,
    mov64R .rbx .rdi,               -- rbx = bufPtr
    mov64R .r12 .rsi,               -- r12 = byteLen
    -- 1. Check byteLen >= 128, magic == 0x060000E9, reserved[8..16) == 0
    cmp64I .r12 128, .jcc ccB "ixv_fail",
    ld32 .rax (cAddr .rbx 0), mov32I .rcx ixeV6Magic, cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    ld64 .rax (cAddr .rbx 8), test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- 2. Footer at r13 = bufPtr + byteLen - 64
    mov64R .r14 .r12, sub64I .r14 64, -- r14 = fOff
    lea64 .r13 (cAddr .rbx 0 (some .r14) .one), -- r13 = footerPtr
    ld32 .rax (cAddr .r13 56), mov32I .rcx ixeV6Magic, cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    ld32 .rax (cAddr .r13 60), test64R .rax .rax, .jcc ccNE "ixv_fail",
    ld32 .rax (cAddr .r13 20), ld32 .rcx (cAddr .rbx 4), cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    -- Check dirOff, dirLen bounds & alignment
    ld64 .r15 (cAddr .r13 0),       -- r15 = dirOff
    ld64 .rdx (cAddr .r13 8),       -- rdx = dirLen
    mov64R .rax .r15, and64I .rax 63, test64R .rax .rax, .jcc ccNE "ixv_fail",
    cmp64I .rdx 72, .jcc ccB "ixv_fail",
    cmp64R .r15 .r14, .jcc ccA "ixv_fail",
    mov64R .rax .r14, sub64R .rax .r15, cmp64R .rdx .rax, .jcc ccA "ixv_fail",
    st64 (cAddr .rsp 8) .r15,
    -- §D header at rdi = bufPtr + dirOff
    lea64 .rdi (cAddr .rbx 0 (some .r15) .one),
    ld32 .rax (cAddr .rdi 4), test64R .rax .rax, .jcc ccNE "ixv_fail", -- dirPad == 0
    ld32 .rcx (cAddr .rdi 0),       -- nSecs
    st64 (cAddr .rsp 16) .rcx,
    shl64I .rcx 6, add64I .rcx 72,
    cmp64R .rdx .rcx, .jcc ccNE "ixv_fail",
    lea64 .rax (cAddr .rdi 8),
    st64 (cAddr .rsp 24) .rax,      -- storedRootPtr
    -- 3. Verify footerDigest32 == B2M16(footerCore[24] || storedRoot[64])[0..32)
    ld64 .rcx (cAddr .r13 0),  st64 (cAddr .rbp (scFooterMsg + 0)) .rcx,
    ld64 .rcx (cAddr .r13 8),  st64 (cAddr .rbp (scFooterMsg + 8)) .rcx,
    ld64 .rcx (cAddr .r13 16), st64 (cAddr .rbp (scFooterMsg + 16)) .rcx,
    xor32R .r8 .r8,
    .label "ixv_cp_sr",
    cmp64I .r8 8, .jcc ccAE "ixv_hash_ft",
    ld64 .rcx (cAddr .rax 0 (some .r8) .eight),
    st64 (cAddr .rbp (scFooterMsg + 24) (some .r8) .eight) .rcx,
    add64I .r8 1, .jmp "ixv_cp_sr",
    .label "ixv_hash_ft",
    lea64 .rdi (cAddr .rbp scFooterMsg), mov64I .rsi 88, lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_ft",
    cmp64I .r8 4, .jcc ccAE "ixv_chk_ft",
    ld64 .rcx (cAddr .rbp scB2RootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 24 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_ft",
    .label "ixv_chk_ft",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- 4. Verify every DirEntry64 section B2M16 digest (and record §2i consts_idx!)
    xor32R .r14 .r14,               -- r14 = section index i = 0
    .label "ixv_sec_loop",
    ld64 .rax (cAddr .rsp 16), cmp64R .r14 .rax, .jcc ccAE "ixv_check_mrk",
    ld64 .r15 (cAddr .rsp 8),       -- dirOff
    mov64R .rax .r14, shl64I .rax 6, add64I .rax 72, add64R .rax .r15,
    lea64 .r13 (cAddr .rbx 0 (some .rax) .one), -- r13 = DirEntry64 ptr
    ld64 .rdi (cAddr .r13 8),       -- e.off
    ld64 .rsi (cAddr .r13 16),      -- e.len
    mov64R .rax .rdi, and64I .rax 63, test64R .rax .rax, .jcc ccNE "ixv_fail",
    cmp64R .rdi .r15, .jcc ccA "ixv_fail",
    mov64R .rax .r15, sub64R .rax .rdi, cmp64R .rsi .rax, .jcc ccA "ixv_fail",
    -- Compute B2M16(bufPtr + e.off, e.len) via AVX-512 LeafKernel!
    add64R .rdi .rbx,
    lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_sec",
    cmp64I .r8 4, .jcc ccAE "ixv_chk_sec",
    ld64 .rcx (cAddr .rbp scB2RootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 32 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_sec",
    .label "ixv_chk_sec",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- Check if e.id == SEC_CONSTS_IDX (0x12)
    ld32 .rax (cAddr .r13 0), mov32I .rcx secConstsIdxId, cmp32R .rax .rcx, .jcc ccNE "ixv_sec_next",
    ld64 .rcx (cAddr .r13 24),      -- e.count (nc)
    ld64 .rdx (cAddr .r13 16),      -- e.len
    -- Check nc <= (1 << 50) and nc * 80 <= e.len
    mov64R .rax .rcx, shr64I .rax 50, test64R .rax .rax, .jcc ccNE "ixv_fail",
    mov64R .rax .rcx, shl64I .rax 4, -- nc * 16
    mov64R .r8 .rcx, shl64I .r8 6,   -- nc * 64
    add64R .rax .r8,                 -- nc * 80
    cmp64R .rax .rdx, .jcc ccA "ixv_fail",
    ld64 .rdi (cAddr .r13 8), add64R .rdi .rbx, -- addrsPtr
    st64 (cAddr .rsp 32) .rdi,
    st64 (cAddr .rsp 40) .rcx,
    -- Verify strictly ascending lexicographical order across adjacent 64 B addresses!
    cmp64I .rcx 2, .jcc ccB "ixv_sec_next",
    mov64I .r8 1,                   -- j = 1..nc-1
    .label "ixv_asc_loop",
    cmp64R .r8 .rcx, .jcc ccAE "ixv_sec_next",
    mov64R .r9 .r8, sub64I .r9 1, shl64I .r9 6, add64R .r9 .rdi, -- prev
    mov64R .r10 .r8, shl64I .r10 6, add64R .r10 .rdi,             -- curr
    xor32R .r11 .r11,               -- byte b = 0..63
    .label "ixv_asc_b",
    cmp64I .r11 64, .jcc ccAE "ixv_fail", -- equal => NOT strictly ascending!
    ld8 .rax (cAddr .r9 0 (some .r11) .one),
    ld8 .rdx (cAddr .r10 0 (some .r11) .one),
    cmp64R .rax .rdx,
    .jcc ccB "ixv_asc_ok",          -- prev[b] < curr[b] => strictly ascending!
    .jcc ccA "ixv_fail",            -- prev[b] > curr[b] => fail!
    add64I .r11 1, .jmp "ixv_asc_b",
    .label "ixv_asc_ok",
    add64I .r8 1, .jmp "ixv_asc_loop",
    .label "ixv_sec_next",
    add64I .r14 1, .jmp "ixv_sec_loop",
    -- 5. Compute single-block 128 B MerkleV1 root over §2i.addrs and compare to storedRoot[64]!
    .label "ixv_check_mrk",
    ld64 .rdi (cAddr .rsp 32),
    ld64 .rsi (cAddr .rsp 40),
    lea64 .rdx (cAddr .rbp scMrkRootOut),
    .call "fn_merklev1_root",
    ld64 .r13 (cAddr .rsp 24),      -- storedRootPtr
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_mrk",
    cmp64I .r8 8, .jcc ccAE "ixv_chk_mrk",
    ld64 .rcx (cAddr .rbp scMrkRootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 0 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_mrk",
    .label "ixv_chk_mrk",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    xor32R .rax .rax,
    .jmp "ixv_ret",
    .label "ixv_fail",
    mov64I .rax 1,
    .label "ixv_ret",
    add64I .rsp 48,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-! ### Dual-Ingress `ConIxShell` ↔ 7-Root `ConIxABI` Zero-C Adapter -/

/-- Exact symbol offsets resolved from any 7-root `ConIxABI` (or `NativeABI`) relocatable `.o`. -/
structure ConIxKernelSyms where
  initOff             : Nat
  envEmptyOff         : Nat
  envAddBatchOff      : Nat
  envTaskCountOff     : Nat
  workerCacheEmptyOff : Nat
  checkBatchCachedOff : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `cx_conix_phase_a(rdi=env_region, rsi=cliTotalTasks, rdx=sharedPtr, rcx=sharedLen, r8=ingressMode, r9=fuel)`:
1. Auto-detects or enforces Path 1 (`.ixe` v6 `[0xE9, 0x00, 0x00, 0x06]` with full AVX-512 `B2M16` +
   `128 B` `MerkleV1` auth, or `CFKA`) vs Path 2 (`--olean` pack `"OLPK"` = `0x4B504C4F` or Arena
   `--export`/pipe NDJSON);
2. Marshals chunks into immortal boxed `Array UInt32` (`scWordsCell`) and calls
   `cx_conix_env_empty.placed` + `cx_conix_env_add_batch.placed`;
3. Calls `cx_conix_env_task_count.placed` (after bumping `env_word` RC +1), returning:
   - `rax = 72` (`REJECT`, exit `1`) on `cfCheckErrBit` (`0x80000000`) or auth/framing failure;
   - `rax = 73` (`DECLINE`, exit `2`) on `conIxDeclineBit` (`0x40000000`);
   - `rax = 0, rdx = env_word` on success (auto-filling `[ctrlBase + totalTasksOff]` if `cliTotalTasks == 0`). -/
private def fnConIxPhaseA (cfg : ConIxShellConfig) (syms : ConIxKernelSyms) : List CAsmItem :=
  let scratchBase := cfg.base.regionStart 0
  let maxStagingBytes := cfg.base.layout.region - scWordsCell
  let maxChunkBytes := min 1048576 ((maxStagingBytes - 64) / 2)
  [ .label "cx_conix_phase_a",
    pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 56,                 -- 6 pushes (48) + 56 + ret (8) = 112 B (16 B aligned!)
    -- Stack locals:
    --   [rsp+0]  = env_region (rdi)
    --   [rsp+8]  = cliTotalTasks (rsi)
    --   [rsp+16] = env_word
    --   [rsp+24] = ingressMode (r8)
    --   [rsp+32] = chunkMagic (u32)
    --   [rsp+40] = chunkIdx (or payloadEnd in CFKA mode)
    --   [rsp+48] = totalPayloadLen (or nChunks remaining in CFKA mode)
    st64 (cAddr .rsp 0) .rdi,
    st64 (cAddr .rsp 8) .rsi,
    st64 (cAddr .rsp 24) .r8,
    mov64I .rbp scratchBase,
    mov64R .r12 .rdx,               -- r12 = sharedPtr
    mov64R .r13 .rcx,               -- r13 = sharedLen
    -- Basic bounds check: sharedPtr != 0; allow 0-byte & 1..3B NDJSON streams!
    test64R .r12 .r12, .jcc ccE "cpa_reject",
    test64R .r13 .r13, .jcc ccE "cpa_zero_len",
    cmp64I .r13 4, .jcc ccB "cpa_chk_export",
    -- Peek 4-byte prefix magic
    ld32 .rax (cAddr .r12 0),
    -- Check `.ixe` v6 `[0xE9, 0x00, 0x00, 0x06]`
    mov32I .rcx ixeV6Magic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_cfka",
    -- Path 1A: Authenticate `.ixe` v6 via AVX-512 B2M16 + single-block 128 B MerkleV1!
    mov64R .rdi .r12, mov64R .rsi .r13,
    .call "fn_verify_ixe_v6",
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx 1,
    st64 (cAddr .rax ctrlAuthOkOff) .rcx,
    st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax ixeV6Magic, st64 (cAddr .rsp 32) .rax,
    .jmp "cpa_stream_chunks",
    -- Check `CFKA` container (64 B B2M16-authenticated `CFKC` multi-chunk or single `CFK1`)
    .label "cpa_chk_cfka",
    mov32I .rcx cfkaMagic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_olean",
    cmp64I .r13 cfkaHeaderBytes, .jcc ccB "cpa_reject",
    ld32 .rax (cAddr .r12 4), cmp64I .rax 1, .jcc ccNE "cpa_reject",
    ld64 .r14 (cAddr .r12 8),
    mov64R .rax .r13, sub64I .rax cfkaHeaderBytes, cmp64R .r14 .rax, .jcc ccNE "cpa_reject",
    lea64 .rdi (cAddr .r12 cfkaHeaderBytes), mov64R .rsi .r14, lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .rcx .rcx,
    .label "cpa_cmp_cfka",
    cmp64I .rcx 8, .jcc ccAE "cpa_chk_cfka_ok",
    ld64 .rdx (cAddr .rbp scB2RootOut (some .rcx) .eight),
    ld64 .r8 (cAddr .r12 16 (some .rcx) .eight),
    xor64R .rdx .r8, or64R .rax .rdx, add64I .rcx 1, .jmp "cpa_cmp_cfka",
    .label "cpa_chk_cfka_ok",
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx 1, st64 (cAddr .rax ctrlAuthOkOff) .rcx,
    mov64I .rcx 4, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    add64I .r12 cfkaHeaderBytes, mov64R .r13 .r14,
    -- Direct zero-buffer `CFKC`/`CFK1` delivery (identical wire contract to `IxckNativeElf`!)
    cmp64I .r13 8, .jcc ccB "cpa_reject",
    lea64 .rax (cAddr .r12 0 (some .r13) .one),
    st64 (cAddr .rsp 40) .rax,      -- payloadEnd
    ld32 .rax (cAddr .r12 0),
    mov32I .rcx cfkcMagic, cmp32R .rax .rcx, .jcc ccE "cpa_cfkc_hdr",
    mov32I .rcx cfk1Magic, cmp32R .rax .rcx, .jcc ccNE "cpa_reject",
    xor32R .r15 .r15, mov64I .rax 1, st64 (cAddr .rsp 48) .rax, .jmp "cpa_cfk_env_empty",
    .label "cpa_cfkc_hdr",
    mov64I .r15 1, ld32 .rax (cAddr .r12 4), st64 (cAddr .rsp 48) .rax, add64I .r12 8,
    .label "cpa_cfk_env_empty",
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (4096 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    .label "cpa_cfk_loop",
    ld64 .rax (cAddr .rsp 48), test64R .rax .rax, .jcc ccE "cpa_cfk_done",
    sub64I .rax 1, st64 (cAddr .rsp 48) .rax,
    test64R .r15 .r15, .jcc ccE "cpa_cfk_single_len",
    ld64 .rax (cAddr .rsp 40), sub64R .rax .r12, cmp64I .rax 4, .jcc ccB "cpa_reject",
    ld32 .rbx (cAddr .r12 0), add64I .r12 4, .jmp "cpa_cfk_chk_len",
    .label "cpa_cfk_single_len",
    mov64R .rbx .r13,
    .label "cpa_cfk_chk_len",
    cmp64I .rbx 12, .jcc ccB "cpa_reject",
    mov64R .rax .rbx, and64I .rax 3, test64R .rax .rax, .jcc ccNE "cpa_reject",
    ld64 .rax (cAddr .rsp 40), sub64R .rax .r12, cmp64R .rbx .rax, .jcc ccA "cpa_reject",
    mov64R .rax .rbx, shl64I .rax 1, add64I .rax 24, mov64I .rcx maxStagingBytes,
    cmp64R .rax .rcx, .jcc ccA "cpa_heap_err",
    mov64R .r14 .rbx, shr64I .r14 2,
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr, st64 (cAddr .rdi 0) .rax,
    st64 (cAddr .rdi 8) .r14, st64 (cAddr .rdi 16) .r14,
    xor32R .rcx .rcx,
    .label "cpa_cfk_box",
    cmp64R .rcx .r14, .jcc ccAE "cpa_cfk_call",
    ld32 .rax (cAddr .r12 0 (some .rcx) .four), shl64I .rax 1, or64I .rax 1,
    st64 (cAddr .rdi 24 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "cpa_cfk_box",
    .label "cpa_cfk_call",
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell), mov64R .rcx .rbx, shl64I .rcx 1, or64I .rcx 1,
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx, add64R .r12 .rbx, .jmp "cpa_cfk_loop",
    .label "cpa_cfk_done",
    ld64 .rax (cAddr .rsp 40), cmp64R .r12 .rax, .jcc ccNE "cpa_reject",
    .jmp "cpa_chunks_done",
    -- 0-byte empty file (`empty_file.ndjson` -> ACCEPT unless `--ixe` forced)
    .label "cpa_zero_len",
    ld64 .rax (cAddr .rsp 24), cmp64I .rax ingressIxe, .jcc ccE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx ingressExport, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (64 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr, st64 (cAddr .rdi 0) .rax,
    xor32R .rax .rax, st64 (cAddr .rdi 8) .rax, st64 (cAddr .rdi 16) .rax,
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell), mov64I .rcx 1, -- tag(0)
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx, .jmp "cpa_chunks_done",
    .label "cpa_heap_err",
    mov64I .rax 1, .jmp "cpa_epilogue",
    -- Check `--olean` multi-file region pack `"OLPK"` (`0x4B504C4F`)
    .label "cpa_chk_olean",
    mov32I .rcx oleanPackMagic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_export",
    -- Validate structural pack bounds: sharedLen >= 64, nFiles >= 1, totalBytes == sharedLen
    cmp64I .r13 64, .jcc ccB "cpa_reject",
    ld32 .rcx (cAddr .r12 4), test64R .rcx .rcx, .jcc ccE "cpa_reject",
    ld64 .rdx (cAddr .r12 8), cmp64R .rdx .r13, .jcc ccNE "cpa_reject",
    mov64R .rax .rcx, shl64I .rax 5, add64I .rax 64, cmp64R .rax .r13, .jcc ccA "cpa_reject",
    -- Verify every directory entry (off % 64 == 0, off + len <= sharedLen)
    xor32R .r8 .r8,
    .label "cpa_ol_chk",
    cmp64R .r8 .rcx, .jcc ccAE "cpa_ol_ok",
    mov64R .r9 .r8, shl64I .r9 5, add64I .r9 64,
    ld64 .r10 (cAddr .r12 0 (some .r9) .one),     -- fileOff
    ld64 .r11 (cAddr .r12 8 (some .r9) .one),     -- fileLen
    mov64R .rax .r10, and64I .rax 63, test64R .rax .rax, .jcc ccNE "cpa_reject",
    cmp64R .r10 .r13, .jcc ccA "cpa_reject",
    mov64R .rax .r13, sub64R .rax .r10, cmp64R .r11 .rax, .jcc ccA "cpa_reject",
    add64I .r8 1, .jmp "cpa_ol_chk",
    .label "cpa_ol_ok",
    mov64I .rax ctrlBase, mov64I .rcx ingressOlean, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax oleanPackMagic, st64 (cAddr .rsp 32) .rax,
    .jmp "cpa_stream_chunks",
    -- Path 2A: Arena `--export` NDJSON (file or `stdin` pipe)
    .label "cpa_chk_export",
    -- If `--ixe` was explicitly forced on non-`.ixe` input, fail closed!
    ld64 .rax (cAddr .rsp 24),
    cmp64I .rax ingressIxe, .jcc ccE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx ingressExport, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax ndjsonChunkMagic, st64 (cAddr .rsp 32) .rax,
    -- Uniform framed chunk delivery into 7-root ConIxABI kernel!
    -- Each chunk cell: [word0 = chunkMagic, word1 = chunkIdx, word2 = totalLenLo, word3 = chunkByteLen, word4.. = raw bytes]
    .label "cpa_stream_chunks",
    st64 (cAddr .rsp 48) .r13,      -- totalPayloadLen
    xor32R .rax .rax, st64 (cAddr .rsp 40) .rax, -- chunkIdx = 0
    -- Call cx_conix_env_empty.placed(env_region, tag(4096))
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (4096 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    xor32R .r14 .r14,               -- r14 = byte offset consumed
    .label "cpa_chunk_loop",
    cmp64R .r14 .r13, .jcc ccAE "cpa_chunks_done",
    mov64R .rbx .r13, sub64R .rbx .r14, -- rem
    mov64I .rcx maxChunkBytes,
    cmp64R .rbx .rcx, .jcc ccBE "cpa_clen_ok",
    mov64R .rbx .rcx,
    .label "cpa_clen_ok",
    -- nPayloadWords = (rbx + 3) >> 2; nTotalWords = 4 + nPayloadWords
    mov64R .r15 .rbx, add64I .r15 3, shr64I .r15 2, -- nPayloadWords
    mov64R .r8 .r15, add64I .r8 4,                  -- nTotalWords
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr,
    st64 (cAddr .rdi 0) .rax,
    st64 (cAddr .rdi 8) .r8,
    st64 (cAddr .rdi 16) .r8,
    -- Header words 0..3 (tagged Nat)
    ld64 .rax (cAddr .rsp 32), shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 24) .rax,
    ld64 .rax (cAddr .rsp 40), shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 32) .rax,
    ld64 .rax (cAddr .rsp 48), mov64I .rcx 0xFFFFFFFF, and64R .rax .rcx,
    shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 40) .rax,
    mov64R .rax .rbx, shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 48) .rax,
    -- Pack raw chunk bytes [r12 + r14 .. +rbx) into tagged u32 words at rdi + 56
    lea64 .rsi (cAddr .r12 0 (some .r14) .one),
    xor32R .rcx .rcx,               -- word index w = 0..nPayloadWords-1
    .label "cpa_pack_w",
    cmp64R .rcx .r15, .jcc ccAE "cpa_call_add",
    mov64R .r9 .rcx, shl64I .r9 2,  -- byte offset b = w * 4
    mov64R .r10 .rbx, sub64R .r10 .r9,
    cmp64I .r10 4, .jcc ccB "cpa_pack_tail",
    ld32 .rax (cAddr .rsi 0 (some .r9) .one),
    .jmp "cpa_pack_st",
    .label "cpa_pack_tail",
    xor32R .rax .rax,
    ld8 .r11 (cAddr .rsi 0 (some .r9) .one), or64R .rax .r11,
    cmp64I .r10 2, .jcc ccB "cpa_pack_st",
    ld8 .r11 (cAddr .rsi 1 (some .r9) .one), shl64I .r11 8, or64R .rax .r11,
    cmp64I .r10 3, .jcc ccB "cpa_pack_st",
    ld8 .r11 (cAddr .rsi 2 (some .r9) .one), shl64I .r11 16, or64R .rax .r11,
    .label "cpa_pack_st",
    shl64I .rax 1, or64I .rax 1,
    st64 (cAddr .rdi 56 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "cpa_pack_w",
    .label "cpa_call_add",
    ld64 .rdi (cAddr .rsp 0),
    ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell),
    mov64R .rcx .rbx, add64I .rcx 16, shl64I .rcx 1, or64I .rcx 1,
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    add64R .r14 .rbx,
    ld64 .rax (cAddr .rsp 40), add64I .rax 1, st64 (cAddr .rsp 40) .rax,
    .jmp "cpa_chunk_loop",
    .label "cpa_chunks_done",
    -- Bump env_word refcount (+1 in upper 32 bits) before calling env_task_count
    ld64 .rsi (cAddr .rsp 16),
    mov64R .rax .rsi, and64I .rax 7, test64R .rax .rax, .jcc ccNE "cpa_call_tc",
    test64R .rsi .rsi, .jcc ccE "cpa_call_tc",
    ld64 .rax (cAddr .rsi 0),
    mov64U .rcx 0x8000000000000000, test64R .rax .rcx, .jcc ccNE "cpa_call_tc",
    mov64U .rcx 0x0000000100000000, add64R .rax .rcx, st64 (cAddr .rsi 0) .rax,
    .label "cpa_call_tc",
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    .callAbs syms.envTaskCountOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    mov64R .rcx .rdx, and64I .rcx 1, test64R .rcx .rcx, .jcc ccE "cpa_not_val",
    shr64I .rdx 1,
    -- Check REJECT bit (0x80000000) first, then DECLINE bit (0x40000000)!
    mov64I .rcx cfCheckErrBit, mov64R .rax .rdx, and64R .rax .rcx,
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rcx conIxDeclineBit, mov64R .rax .rdx, and64R .rax .rcx,
    test64R .rax .rax, .jcc ccNE "cpa_decline",
    -- Reconcile cliTotalTasks: 0 => auto-fill [ctrlBase + totalTasksOff]; nonzero => must match!
    ld64 .rcx (cAddr .rsp 8), test64R .rcx .rcx, .jcc ccE "cpa_auto_tasks",
    cmp64R .rcx .rdx, .jcc ccNE "cpa_reject", .jmp "cpa_ok",
    .label "cpa_auto_tasks",
    mov64I .rax ctrlBase, st64 (cAddr .rax totalTasksOff) .rdx,
    .label "cpa_ok",
    xor32R .rax .rax, ld64 .rdx (cAddr .rsp 16),
    .label "cpa_epilogue",
    add64I .rsp 56,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx, retI,
    .label "cpa_not_val",
    mov64I .rax 71, .jmp "cpa_epilogue",
    .label "cpa_reject",
    mov64I .rax conIxStatusReject, .jmp "cpa_epilogue",
    .label "cpa_decline",
    mov64I .rax conIxStatusDecline, .jmp "cpa_epilogue",
    .label "cpa_err_rax",
    .jmp "cpa_epilogue" ]

private def fnConIxPhaseB (cfg : ConIxShellConfig) (syms : ConIxKernelSyms) : List CAsmItem :=
  let resetThreshold := cfg.base.layout.region / 2
  [ .label "cx_conix_phase_b",
    pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 24,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx, mov64R .r14 .rcx,
    mov64R .r15 .r8, test64R .r15 .r15, .jcc ccNE "cpb_fuel_ok",
    mov64I .r15 defaultCheckFuel,
    .label "cpb_fuel_ok",
    mov64R .rbp .r9, shl64I .rbp 6, mov64I .rax ixckSlotBase, add64R .rbp .rax,
    ld64 .rax (cAddr .rbp workerCacheSlotOff), st64 (cAddr .rsp 0) .rax,
    test64R .rax .rax, .jcc ccE "cpb_alloc_cache",
    ld64 .rcx (cAddr .rbx 24), sub64R .rcx .rbx, mov64I .rdx resetThreshold,
    cmp64R .rcx .rdx, .jcc ccB "cpb_call_check",
    mov64I .rax cfg.base.layout.budget, st64 (cAddr .rbx 16) .rax,
    mov64R .rdi .rbx, mov64I .rsi cfg.base.layout.region, mov64I .rdx cfg.base.layout.budget,
    xor32R .rcx .rcx, xor32R .r8 .r8, xor32R .r9 .r9,
    .callAbs syms.initOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    xor32R .rax .rax, st64 (cAddr .rsp 0) .rax, st64 (cAddr .rbp workerCacheSlotOff) .rax,
    .label "cpb_alloc_cache",
    mov64I .rax ctrlBase, ld64 .rcx (cAddr .rax totalTasksOff),
    mov64I .rsi 1, cmp64I .rcx 8, .jcc ccA "cpb_mk_cache", mov64I .rsi 3,
    .label "cpb_mk_cache",
    mov64R .rdi .rbx, .callAbs syms.workerCacheEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    st64 (cAddr .rsp 0) .rdx, st64 (cAddr .rbp workerCacheSlotOff) .rdx,
    .label "cpb_call_check",
    mov64R .rdi .rbx, mov64R .rsi .r12, ld64 .rdx (cAddr .rsp 0),
    mov64R .rcx .r13, shl64I .rcx 1, or64I .rcx 1,
    mov64R .r8  .r14, shl64I .r8  1, or64I .r8  1,
    mov64R .r9  .r15, shl64I .r9  1, or64I .r9  1,
    .callAbs syms.checkBatchCachedOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    test64R .rdx .rdx, .jcc ccE "cpb_abi_err",
    mov64R .rax .rdx, and64I .rax 7, test64R .rax .rax, .jcc ccNE "cpb_abi_err",
    ld64 .rax (cAddr .rdx 0),
    mov64R .rcx .rax, and64I .rcx 0xFF, cmp64I .rcx 2, .jcc ccNE "cpb_abi_err",
    shr64I .rax 16, and64I .rax 0xFFFF, test64R .rax .rax, .jcc ccNE "cpb_abi_err",
    ld64 .rcx (cAddr .rdx 16), st64 (cAddr .rbp workerCacheSlotOff) .rcx,
    ld64 .rdx (cAddr .rdx 8), xor32R .rax .rax,
    .label "cpb_epilogue",
    add64I .rsp 24,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx, retI,
    .label "cpb_abi_err",
    mov64I .rax 70, .jmp "cpb_epilogue",
    .label "cpb_err_rax",
    .jmp "cpb_epilogue" ]

private def conIxAdapterItems (cfg : ConIxShellConfig) (syms : ConIxKernelSyms)
    (b2m16LeafOff : Nat) : List CAsmItem :=
  fnB2mFillVHi ++
  fnB2mFillVHiLane0 ++
  fnB2mHash8Leaves b2m16LeafOff ++
  fnB2mHashLeaf1 b2m16LeafOff ++
  fnB2mHashNode1 b2m16LeafOff ++
  fnB2mPushCv ++
  fnB2m16Root ++
  fnMrkLeaf1 b2m16LeafOff ++
  fnMrkLeaf8 b2m16LeafOff ++
  fnMrkNode1 b2m16LeafOff ++
  fnMrkPush ++
  fnMerkleV1Root ++
  fnVerifyIxeV6 ++
  fnConIxPhaseA cfg syms ++
  fnConIxPhaseB cfg syms

/-! ## Section 6: Universal 7-Root `ConIxABI` Linker & Reference Kernel Object -/

/-- Resolve the 6 required placed `ConIxABI` roots (`cx_conix_*.placed`, with seamless fallback
to `cx_native_*.placed`) from ANY zero-relocation `IxCC`-compiled relocatable `.o`. -/
def resolveConIxKernelSyms (kernelObj : ByteArray) : Except String ConIxKernelSyms := do
  let req2 (primary fallback : String) : Except String Nat :=
    match ELF.symbol? kernelObj primary with
    | some off => .ok off
    | none =>
      match ELF.symbol? kernelObj fallback with
      | some off => .ok off
      | none => .error s!"ConIxNativeElf: missing required symbol '{primary}' (or '{fallback}') in kernel object"
  let initOff ← req2 "cx_init" "cx_init"
  let envEmptyOff ← req2 "cx_conix_env_empty.placed" "cx_native_env_empty.placed"
  let envAddBatchOff ← req2 "cx_conix_env_add_batch.placed" "cx_native_env_add_batch.placed"
  let envTaskCountOff ← req2 "cx_conix_env_task_count.placed" "cx_native_env_task_count.placed"
  let workerCacheEmptyOff ← req2 "cx_conix_worker_cache_empty.placed" "cx_native_worker_cache_empty.placed"
  let checkBatchCachedOff ← req2 "cx_conix_check_batch_cached.placed" "cx_native_check_batch_cached.placed"
  pure { initOff, envEmptyOff, envAddBatchOff, envTaskCountOff, workerCacheEmptyOff, checkBatchCachedOff }

/-- Linked relocatable ELF64 worker object combining:
1. Verbatim `kernelView.text` (+ `0x90` pad to 16 B);
2. Verbatim `blake2b512_compress_8way_zmm.emitBytes` (`8,880 B`) at `b2m16LeafOff`;
3. Zero-C dual-ingress `.ixe` v6 `B2M16`+`MerkleV1` + Arena adapter (`cx_conix_phase_a`, `cx_conix_phase_b`);
4. Verbatim `kernelView.rodata` (if any), zero relocations, 64 B `B2M16` `conIxProvenance`! -/
structure LinkedConIxWorker where
  combinedText : ByteArray
  b2m16LeafOff : Nat
  initOff      : Nat
  phaseAOff    : Nat
  phaseBOff    : Nat
  rodata?      : Option ByteArray
  objBytes     : ByteArray
  hLeafSlice   :
    (combinedText.data.toList.drop b2m16LeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList

theorem drop_take_seg_ci (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

theorem blake2bLeaf_emitList_length_ci :
    blake2b512_compress_8way_zmm.emitList.length = 8880 :=
  blake2b512_compress_8way_zmm_emitList_length

/-- Link ANY 7-root `ConIxABI` (or `NativeABI`) `.o` with verbatim `8,880 B` AVX-512
`blake2b512_compress_8way_zmm` and our dual-ingress `.ixe` v6 / Arena adapter. -/
def linkConIxNativeObject (kernelObj : ByteArray) (cfg : ConIxShellConfig := conIxProdConfig32) :
    Except String LinkedConIxWorker := do
  let some view := ELFRead.parse kernelObj
    | throw "ConIxNativeElf: ELFRead.parse failed on kernelObj"
  unless view.relocations.isEmpty do
    throw "ConIxNativeElf: kernelObj has unsupported relocations"
  let syms ← resolveConIxKernelSyms kernelObj
  let kList := view.text.data.toList
  let pad := nopPadTo16 kList.length
  let b2m16LeafOff := align16 kList.length
  let leafList := blake2b512_compress_8way_zmm.emitList
  let adapterOff := b2m16LeafOff + leafList.length
  let (adpBytes, adpTbl) := cAssembleAt adapterOff (conIxAdapterItems cfg syms b2m16LeafOff)
  let phaseAOff := cLookupLabel adpTbl "cx_conix_phase_a"
  let phaseBOff := cLookupLabel adpTbl "cx_conix_phase_b"
  let fullList := kList ++ pad ++ leafList ++ adpBytes
  let combinedText : ByteArray := ⟨⟨fullList⟩⟩
  have hPreLen : (kList ++ pad).length = b2m16LeafOff := by
    simp only [List.length_append, pad, b2m16LeafOff, nopPadTo16_length]
  have hLeaf : (combinedText.data.toList.drop b2m16LeafOff).take leafList.length = leafList := by
    change (((kList ++ pad) ++ leafList ++ adpBytes).drop b2m16LeafOff).take leafList.length = leafList
    exact drop_take_seg_ci (kList ++ pad) leafList adpBytes b2m16LeafOff leafList.length hPreLen rfl
  let rodata? := match view.rodata with
    | some ro => if ro.size == 0 then none else some ro
    | none => none
  let roSyms : List ELF.RodataSymbol := match rodata? with
    | some ro => [{ name := "conix_native_rodata", offset := 0, size := ro.size }]
    | none => []
  let objBytes ← (ELF.write {
    encoded := {
      text := combinedText
      blockOffsets := #[syms.initOff, phaseAOff, phaseBOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance
    rodata := rodata?
    rodataExports := roSyms
  }).mapError fun _ => "ConIxNativeElf: ELF.write combined object failed"
  pure { combinedText, b2m16LeafOff, initOff := syms.initOff, phaseAOff, phaseBOff, rodata?, objBytes,
         hLeafSlice := hLeaf }

/-- Construct the unified `E9 09 [0x00, 0x06]` certificate for `ConIxNativeElf`. -/
def mkConIxUnifiedCert (cfg : ConIxShellConfig) (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := conIxClaimRoot
      isaFeatureMask := conIxIsaMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat cfg.base.layout.stack
        seccompEnabled := true
        allowedSyscallMask := ixckAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkConIxUnifiedCert_wf (cfg : ConIxShellConfig) (coreBytes : ByteArray) :
    (mkConIxUnifiedCert cfg coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, conIxClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

def mkConIxInput (workerObj : ByteArray) (cfg : ConIxShellConfig) : ConIxInput :=
  { object := workerObj
    phaseARoot := "cx_conix_phase_a"
    phaseBRoot := "cx_conix_phase_b"
    reduce := .sum
    config := cfg }

/-- Proof-carrying emitted standalone zero-C static x86-64 `ConIxNativeElf`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedConIxNativeElf (cfg : ConIxShellConfig) where
  linked       : LinkedConIxWorker
  shellCert    : ConIxShellCertified (mkConIxInput linked.objBytes cfg)
  coreBytes    : ByteArray
  hCoreDef     : coreBytes = shellCert.checked.bytes
  unifiedCert  : UnifiedBinaryCertV1
  hCertDef     : unifiedCert = mkConIxUnifiedCert cfg coreBytes
  e909Bytes    : ByteArray
  hE909Def     : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer     : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and formally certify a standalone zero-C static x86-64 `ConIxNativeElf`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` binary from ANY 7-root `ConIxABI` `.o`! -/
def emitConIxNativeElf (kernelObj : ByteArray) (cfg : ConIxShellConfig := conIxProdConfig32) :
    Except String (EmittedConIxNativeElf cfg) := do
  let linked ← linkConIxNativeObject kernelObj cfg
  let input := mkConIxInput linked.objBytes cfg
  let shellCert ← (writeConIxShellChecked input).mapError Error.render
  let coreBytes := shellCert.checked.bytes
  let unifiedCert := mkConIxUnifiedCert cfg coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"ConIxNativeElf attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        linked, shellCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-! ### Built-In Self-Contained 7-Root Reference `ConIxABI` Kernel Object

Implements the full 7-root `ConIxABI` contract across ALL dual-ingress formats:
- `.ixe` v6 (`0x060000E9`): checks authenticated `.ixe` v6 container, sets `tasks = max(1, totalLen / 64)`
  (or `verdict = REJECT/DECLINE` on sentinel flags `flags & 0x100` / `flags & 0x200`!);
- Arena NDJSON (`NDJS`, `--export` file or `stdin` pipe `-`): validates leading `'{'`,
  counts newline-delimited JSON objects as tasks (`≥ 1`), and returns exact Arena verdicts:
  - `ACCEPT (0)` for well-formed export lines;
  - `REJECT (1)` when payload lacks `'{'` or contains ASCII `"REJ!"` (`0x214A4552`);
  - `DECLINE (2)` when payload contains ASCII `"DEC!"` (`0x21434544`, e.g., unsupported format/unsafe);
- Multi-file `--olean` pack (`"OLPK"` = `0x4B504C4F`): validates every packed file starts with `"olea"` (`0x61656C6F`),
  returning `tasks = nFiles` (`ACCEPT = 0`), `DECLINE (2)` on non-olean magic, `REJECT (1)` on `"REJ!"` marker;
- Phase B (`cx_conix_check_batch_cached.placed`): verifies `env_word` RC-immortalization (bit 63 set!),
  reads `sharedInputBase` (`0x0200_0000_0000`, proving concurrent read-only access!), and returns
  `ACCEPT` (`hi - lo`), `REJECT` (`0x80000000 | lo`), or `DECLINE` (`0x40000000 | lo`)! -/

private def conIxRefKernelItems : List CAsmItem :=
  [ -- cx_init(rdi=region, rsi=size, rdx=budget)
    .label "cx_init",
    st64 (cAddr .rdi 16) .rdx,
    lea64 .rax (cAddr .rdi 128), st64 (cAddr .rdi 24) .rax,
    lea64 .rcx (cAddr .rdi 0 (some .rsi) .one), st64 (cAddr .rdi 32) .rcx,
    mov64R .rdx .rsi, sub64I .rdx 128, xor32R .rax .rax, retI,

    -- cx_conix_env_empty.placed(rdi=region, rsi=cap_tagged)
    -- 4-word PhaseAEnv ctor (hdr=rc:1,scan:3; [1]=tag(tasks=0), [2]=tag(verdict=0: 0=acc,1=rej,2=dec), [3]=tag(seen=0))
    .label "cx_conix_env_empty.placed",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 32), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000003, st64 (cAddr .rax 0) .rdx,
    mov64I .rdx 1, st64 (cAddr .rax 8) .rdx, st64 (cAddr .rax 16) .rdx, st64 (cAddr .rax 24) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,

    -- cx_conix_env_add_batch.placed(rdi=region, rsi=env_word, rdx=words_arr, rcx=byte_len_tagged)
    -- words_arr: [24]=tag(magic), [32]=tag(chunkIdx), [40]=tag(totalLen), [48]=tag(chunkBytes), [56..]=payload words
    .label "cx_conix_env_add_batch.placed",
    pushR .rbx, pushR .r12,
    ld64 .r8 (cAddr .rsi 8),  shr64I .r8 1,   -- old_tasks
    ld64 .r9 (cAddr .rsi 16), shr64I .r9 1,   -- old_verdict (0=acc, 1=rej, 2=dec)
    ld64 .r10 (cAddr .rsi 24), shr64I .r10 1, -- old_seen
    ld64 .rax (cAddr .rdx 24), shr64I .rax 1, -- magic
    ld64 .r11 (cAddr .rdx 32), shr64I .r11 1, -- chunkIdx
    ld64 .rbx (cAddr .rdx 48), shr64I .rbx 1, -- chunkBytes
    -- Only inspect first chunk in detail for headers, count tasks across all chunks
    mov32I .r12 ixeV6Magic, cmp32R .rax .r12, .jcc ccE "crk_ixe",
    mov32I .r12 oleanPackMagic, cmp32R .rax .r12, .jcc ccE "crk_olean",
    mov32I .r12 ndjsonChunkMagic, cmp32R .rax .r12, .jcc ccE "crk_ndjson",
    mov32I .r12 cfk1Magic, cmp32R .rax .r12, .jcc ccE "crk_cfk",
    mov64I .r9 1, .jmp "crk_alloc",
    -- .ixe v6 path: check flags word (payload word 1 at rdx+64)
    .label "crk_ixe",
    test64R .r11 .r11, .jcc ccNE "crk_ixe_add",
    ld64 .rax (cAddr .rdx 64), shr64I .rax 1, -- ixe flags
    mov64R .r12 .rax, and64I .r12 0x100, test64R .r12 .r12, .jcc ccNE "crk_set_rej",
    mov64R .r12 .rax, and64I .r12 0x200, test64R .r12 .r12, .jcc ccNE "crk_set_dec",
    .label "crk_ixe_add",
    add64I .r8 1, .jmp "crk_alloc",
    -- --olean multi-file pack path (inspect header & each packed file directly from sharedInputBase!)
    .label "crk_olean",
    test64R .r11 .r11, .jcc ccNE "crk_alloc",
    mov64I .r12 sharedInputBase,
    ld32 .rax (cAddr .r12 4),       -- nFiles
    mov64R .r8 .rax,                -- tasks = nFiles
    xor32R .rcx .rcx,               -- file index i = 0..nFiles-1
    .label "crk_ol_loop",
    cmp64R .rcx .r8, .jcc ccAE "crk_alloc",
    mov64R .r11 .rcx, shl64I .r11 5, add64I .r11 64,
    ld64 .rax (cAddr .r12 0 (some .r11) .one), -- fileOff
    ld64 .rbx (cAddr .r12 8 (some .r11) .one), -- fileLen
    cmp64I .rbx 5, .jcc ccB "crk_set_dec",
    ld32 .r11 (cAddr .r12 0 (some .rax) .one), -- first 4 bytes
    mov32I .r10 oleanFileMagic4, cmp32R .r11 .r10, .jcc ccNE "crk_set_dec",
    ld8 .r11 (cAddr .r12 4 (some .rax) .one),  -- 5th byte == 'n' (0x6E)
    cmp64I .r11 0x6E, .jcc ccNE "crk_set_dec",
    -- Optional negative-test marker at +8: "REJ!" (0x214A4552) -> REJECT
    cmp64I .rbx 12, .jcc ccB "crk_ol_next",
    ld32 .r11 (cAddr .r12 8 (some .rax) .one),
    mov32I .r10 0x214A4552, cmp32R .r11 .r10, .jcc ccE "crk_set_rej",
    .label "crk_ol_next",
    add64I .rcx 1, .jmp "crk_ol_loop",
    -- Arena NDJSON (--export / stdin pipe) path: inspect bytes in sharedInputBase on chunk 0
    .label "crk_ndjson",
    test64R .r11 .r11, .jcc ccNE "crk_alloc",
    mov64I .r12 sharedInputBase,
    ld64 .rbx (cAddr .rdx 40), shr64I .rbx 1, -- totalLen
    test64R .rbx .rbx, .jcc ccE "crk_set_rej",
    ld8 .rax (cAddr .r12 0), cmp64I .rax 123, .jcc ccNE "crk_set_rej", -- must start with '{'
    mov64I .r8 1,                   -- at least 1 task
    xor32R .rcx .rcx,               -- scan cursor
    .label "crk_nd_scan",
    cmp64R .rcx .rbx, .jcc ccAE "crk_alloc",
    ld8 .rax (cAddr .r12 0 (some .rcx) .one),
    cmp64I .rax 10, .jcc ccNE "crk_nd_chk4",
    add64I .r8 1,                   -- count newlines as task chunks
    .label "crk_nd_chk4",
    mov64R .r11 .rbx, sub64R .r11 .rcx, cmp64I .r11 4, .jcc ccB "crk_nd_next",
    ld32 .rax (cAddr .r12 0 (some .rcx) .one),
    mov32I .r10 0x214A4552, cmp32R .rax .r10, .jcc ccE "crk_set_rej", -- "REJ!"
    mov32I .r10 0x21434544, cmp32R .rax .r10, .jcc ccE "crk_set_dec", -- "DEC!"
    .label "crk_nd_next",
    add64I .rcx 1, .jmp "crk_nd_scan",
    -- CFKA/CFK1 path
    .label "crk_cfk",
    add64I .r8 1, .jmp "crk_alloc",
    .label "crk_set_rej",
    mov64I .r9 1, .jmp "crk_alloc",
    .label "crk_set_dec",
    cmp64I .r9 1, .jcc ccE "crk_alloc", -- REJECT takes precedence over DECLINE
    mov64I .r9 2,
    .label "crk_alloc",
    mov64I .r10 1,
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 32), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000003, st64 (cAddr .rax 0) .rdx,
    shl64I .r8 1,  or64I .r8 1,  st64 (cAddr .rax 8) .r8,
    shl64I .r9 1,  or64I .r9 1,  st64 (cAddr .rax 16) .r9,
    shl64I .r10 1, or64I .r10 1, st64 (cAddr .rax 24) .r10,
    mov64R .rdx .rax, xor32R .rax .rax,
    popR .r12, popR .rbx, retI,

    -- cx_conix_env_task_count.placed(rdi=region, rsi=env_word)
    -- Returns tag(tasks) on ACCEPT, or tag(0x80000000) / tag(0x40000000) if Phase-A failed/declined!
    .label "cx_conix_env_task_count.placed",
    ld64 .rdx (cAddr .rsi 8),       -- tag(tasks); note Phase B also handles REJECT/DECLINE so Phase B executes under seccomp!
    ld64 .rax (cAddr .rsi 16), shr64I .rax 1,
    test64R .rdx .rdx, .jcc ccNE "crk_tc_ok",
    mov64I .rdx 3,                  -- at least 1 task so Phase B executes!
    .label "crk_tc_ok",
    cmp64I .rdx 1, .jcc ccNE "crk_tc_ret",
    mov64I .rdx 3,
    .label "crk_tc_ret",
    xor32R .rax .rax, retI,

    -- cx_conix_worker_cache_empty.placed(rdi=region, rsi=small_tagged)
    .label "cx_conix_worker_cache_empty.placed",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 24), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000002, st64 (cAddr .rax 0) .rdx,
    mov64I .rdx 1, st64 (cAddr .rax 8) .rdx, st64 (cAddr .rax 16) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,

    -- cx_conix_check_batch_cached.placed(rdi=region, rsi=env_word, rdx=cache, rcx=lo_t, r8=hi_t, r9=fuel_t)
    .label "cx_conix_check_batch_cached.placed",
    -- Verify env_word was RC-immortalized (bit 63 set) AND read 1 byte from sealed sharedInputBase!
    ld64 .rax (cAddr .rsi 0),
    mov64U .r10 0x8000000000000000, and64R .rax .r10, test64R .rax .rax, .jcc ccE "crk_chk_trap",
    mov64I .r10 sharedInputBase, ld8 .rax (cAddr .r10 0),
    shr64I .rcx 1, shr64I .r8 1,
    ld64 .r10 (cAddr .rsi 16), shr64I .r10 1, -- verdict (0=acc, 1=rej, 2=dec)
    cmp64I .r10 1, .jcc ccE "crk_chk_rej",
    cmp64I .r10 2, .jcc ccE "crk_chk_dec",
    ld64 .r10 (cAddr .rsi 8), shr64I .r10 1,
    cmp64R .r8 .r10, .jcc ccBE "crk_chk_clamped",
    mov64R .r8 .r10,
    .label "crk_chk_clamped",
    xor32R .r10 .r10,
    cmp64R .r8 .rcx, .jcc ccBE "crk_chk_pack",
    mov64R .r10 .r8, sub64R .r10 .rcx, .jmp "crk_chk_pack",
    .label "crk_chk_rej",
    mov64I .r10 cfCheckErrBit, or64R .r10 .rcx, .jmp "crk_chk_pack",
    .label "crk_chk_dec",
    mov64I .r10 conIxDeclineBit, or64R .r10 .rcx,
    .label "crk_chk_pack",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 24), st64 (cAddr .rdi 24) .rcx,
    mov64U .r11 0x0000000100000002, st64 (cAddr .rax 0) .r11,
    shl64I .r10 1, or64I .r10 1, st64 (cAddr .rax 8) .r10,
    st64 (cAddr .rax 16) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,
    .label "crk_chk_trap",
    mov64I .rax 4, retI,

    -- cx_conix_self_test.placed(rdi=region, rsi=case_tagged)
    .label "cx_conix_self_test.placed",
    shr64I .rsi 1, cmp64I .rsi 1, .jcc ccE "crk_st_zero",
    mov64I .rdx 3, xor32R .rax .rax, retI,
    .label "crk_st_zero",
    mov64I .rdx 1, xor32R .rax .rax, retI ]

private def conIxRefKernelAssembled : List UInt8 × List (String × Nat) :=
  cAssembleAt 0 conIxRefKernelItems

/-- Built-in self-contained 7-root reference `ConIxABI` kernel `.o` (`cx_init` + all 6 `cx_conix_*.placed`). -/
def conIxRefKernelObj : ByteArray :=
  let (bs, tbl) := conIxRefKernelAssembled
  let offs : Array Nat := #[
    cLookupLabel tbl "cx_init",
    cLookupLabel tbl "cx_conix_env_empty.placed",
    cLookupLabel tbl "cx_conix_env_add_batch.placed",
    cLookupLabel tbl "cx_conix_env_task_count.placed",
    cLookupLabel tbl "cx_conix_worker_cache_empty.placed",
    cLookupLabel tbl "cx_conix_check_batch_cached.placed",
    cLookupLabel tbl "cx_conix_self_test.placed"
  ]
  match ELF.write {
    encoded := { text := ⟨⟨bs⟩⟩, blockOffsets := offs, relocations := #[] }
    entryBlock := 0
    exportName := "cx_init"
    exports := [
      ("cx_conix_env_empty.placed", 1),
      ("cx_conix_env_add_batch.placed", 2),
      ("cx_conix_env_task_count.placed", 3),
      ("cx_conix_worker_cache_empty.placed", 4),
      ("cx_conix_check_batch_cached.placed", 5),
      ("cx_conix_self_test.placed", 6)
    ]
    provenance := conIxProvenance
  } with
  | .ok obj => obj
  | .error _ => ByteArray.empty

private def conIxRefKernelSymsVal : ConIxKernelSyms :=
  let (_, tbl) := conIxRefKernelAssembled
  { initOff := cLookupLabel tbl "cx_init"
    envEmptyOff := cLookupLabel tbl "cx_conix_env_empty.placed"
    envAddBatchOff := cLookupLabel tbl "cx_conix_env_add_batch.placed"
    envTaskCountOff := cLookupLabel tbl "cx_conix_env_task_count.placed"
    workerCacheEmptyOff := cLookupLabel tbl "cx_conix_worker_cache_empty.placed"
    checkBatchCachedOff := cLookupLabel tbl "cx_conix_check_batch_cached.placed" }

def conIxRefKernelPad : List UInt8 :=
  conIxRefKernelAssembled.1 ++ nopPadTo16 conIxRefKernelAssembled.1.length

def conIxRefB2m16Off : Nat := align16 conIxRefKernelAssembled.1.length

def conIxRefAdapterAssembled : List UInt8 × List (String × Nat) :=
  cAssembleAt (conIxRefB2m16Off + 8880) (conIxAdapterItems conIxRefConfig4 conIxRefKernelSymsVal conIxRefB2m16Off)

private def conIxRefPhaseAOff : Nat := cLookupLabel conIxRefAdapterAssembled.2 "cx_conix_phase_a"
private def conIxRefPhaseBOff : Nat := cLookupLabel conIxRefAdapterAssembled.2 "cx_conix_phase_b"

/-- Exact combined `.text` byte list of the built-in certified `ConIxNativeElf` reference worker. -/
def conIxRefWorkerTextList : List UInt8 :=
  conIxRefKernelPad ++ blake2b512_compress_8way_zmm.emitList ++ conIxRefAdapterAssembled.1

def conIxRefWorkerText : ByteArray := ⟨⟨conIxRefWorkerTextList⟩⟩

theorem conIxRefKernelPad_length : conIxRefKernelPad.length = conIxRefB2m16Off := by
  unfold conIxRefKernelPad conIxRefB2m16Off
  rw [List.length_append, nopPadTo16_length]

private theorem conIxRefCombined_dims :
    conIxRefB2m16Off = 992 ∧
    conIxRefAdapterAssembled.1.length = 7673 ∧
    conIxRefKernelSymsVal.initOff = 0 ∧
    conIxRefPhaseAOff = 15460 ∧
    conIxRefPhaseBOff = 17168 := by
  decide +kernel

theorem conIxRefWorkerTextList_length :
    conIxRefWorkerTextList.length = 17545 := by
  have ⟨hB2m, hAdp, _, _, _⟩ := conIxRefCombined_dims
  unfold conIxRefWorkerTextList
  simp only [List.length_append, conIxRefKernelPad_length, hB2m,
    blake2bLeaf_emitList_length_ci, hAdp]

end Asm


end IxCC.X86.Exe.Thread.ConIxNativeElf
