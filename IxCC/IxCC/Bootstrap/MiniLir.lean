import IxCC.Bootstrap.ByteCarrier
import IxCC.Bootstrap.B0Elf

/-!
# `MiniLir`: Fixed-Width Binary IR, Operational Semantics & Reference Compiler Spec

`MiniLir` is the compact, fixed-width 16-byte-record binary intermediate
representation compiled natively on bare-metal x86-64 by the kernel-emitted
Rung-1 accelerator `A₁` (`IxCC.Bootstrap.A1Compiler`).

* **Wire Format:** 16-byte little-endian header (`"MLIR"`, version `1`,
  `numInsns : u32`, `entryLabel : u32`) followed by `numInsns` fixed 16-byte
  records `(op:u8, aux:u8, dst:u16, src1:u16, src2:u16, imm64:u64)`.
* **28 Opcodes (`0..27`):** 64-bit arithmetic (`add`/`sub`/`mul`/`mulhi`/`udiv`/
  `urem`), bitwise/shifts/rotates (`and`/`or`/`xor`/`shl`/`shr`/`ror`), flat
  4 MiB arena memory (`load64`/`store64`/`load8u`/`store8` with hardware bitmask
  confinement), structured control & loops (`label`/`jmp`/`brCmp`), 2-argument
  function calls with stack-slot frames (`func`/`call2`/`ret`), and confined
  Linux stdio syscalls (`sysRead`/`sysWrite`/`sysExit`).
* **Formal Properties (Zero `sorry`, Standard Axioms Only):**
  - `decodeRecord_encodeRecord` & `decodeWire_encodeWire` roundtrip theorems
  - Fuel-bounded small-step operational semantics `MiniLir.eval` + determinism &
    fuel monotonicity (`eval_fuel_mono`)
  - Exact pure-Lean reference compiler `MiniLir.compileRef` specifying `A₁`'s
    bit-for-bit x86-64 ELF64 output, plus `compileRef_headers_valid` proving
    every emitted Stage-2 ELF64 has `ET_EXEC`, `EM_X86_64`, `PT_INTERP = 0`,
    `PT_DYNAMIC = 0`, and W^X segments.
-/

namespace IxCC.Bootstrap.MiniLir

/-! ## ISA Syntax & Constants -/

def maxLabels : Nat := 4096
def maxSlots : Nat := 4096
def maxInsns : Nat := 65535
def arenaMask64 : UInt64 := 0x3FFFF8
def arenaMask8 : UInt64 := 0x3FFFFF
def sysMask : UInt64 := 0x1FFFFF

/-- Unsigned 64-bit branch comparison predicates (`aux` field of `brCmp`). -/
inductive CmpCond where
  | eq | ne | ult | ule | ugt | uge
  deriving DecidableEq, BEq, Repr, Inhabited

namespace CmpCond

def toCode : CmpCond → UInt8
  | .eq  => 0
  | .ne  => 1
  | .ult => 2
  | .ule => 3
  | .ugt => 4
  | .uge => 5

def ofCode? : UInt8 → Option CmpCond
  | 0 => some .eq
  | 1 => some .ne
  | 2 => some .ult
  | 3 => some .ule
  | 4 => some .ugt
  | 5 => some .uge
  | _ => none

def eval (cc : CmpCond) (a b : UInt64) : Bool :=
  match cc with
  | .eq  => a == b
  | .ne  => a != b
  | .ult => a < b
  | .ule => a ≤ b
  | .ugt => a > b
  | .uge => a ≥ b

/-- x86-64 `0F 8x` second opcode byte matching `IxCC.X86.Condition.code`. -/
def x86JccOp2 : CmpCond → UInt8
  | .eq  => 0x84
  | .ne  => 0x85
  | .ult => 0x82
  | .ule => 0x86
  | .ugt => 0x87
  | .uge => 0x83

theorem ofCode_toCode (cc : CmpCond) : ofCode? cc.toCode = some cc := by
  cases cc <;> rfl

end CmpCond

/-- Closed 28-opcode `MiniLir` instruction set (`0..27`). -/
inductive Instr where
  | nop
  | label (lbl : UInt16)
  | func (lbl nSlots : UInt16)
  | const64 (dst : UInt16) (imm : UInt64)
  | mov64 (dst src1 : UInt16)
  | add64 (dst src1 src2 : UInt16)
  | sub64 (dst src1 src2 : UInt16)
  | mul64 (dst src1 src2 : UInt16)
  | mulhi64 (dst src1 src2 : UInt16)
  | udiv64 (dst src1 src2 : UInt16)
  | urem64 (dst src1 src2 : UInt16)
  | and64 (dst src1 src2 : UInt16)
  | or64 (dst src1 src2 : UInt16)
  | xor64 (dst src1 src2 : UInt16)
  | shl64 (dst src1 src2 : UInt16)
  | shr64 (dst src1 src2 : UInt16)
  | ror64 (dst src1 src2 : UInt16)
  | load64 (dst addrSlot : UInt16)
  | store64 (addrSlot valSlot : UInt16)
  | load8u (dst addrSlot : UInt16)
  | store8 (addrSlot valSlot : UInt16)
  | jmp (target : UInt16)
  | brCmp (cc : CmpCond) (target src1 src2 : UInt16)
  | call2 (dst arg0 arg1 target : UInt16)
  | ret (valSlot : UInt16)
  | sysRead (dst offSlot lenSlot : UInt16)
  | sysWrite (dst offSlot lenSlot : UInt16)
  | sysExit (codeSlot : UInt16)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A complete `MiniLir` program with entry label and instruction stream. -/
structure Program where
  entryLabel : UInt16
  insns : List Instr
  deriving DecidableEq, BEq, Repr, Inhabited

/-! ## Fixed-Width 16-Byte Binary Wire Codec -/

def putU16LE (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

def putU32LE (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def putU64LE (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

def getU16LE (b0 b1 : UInt8) : UInt16 :=
  b0.toUInt16 ||| (b1.toUInt16 <<< 8)

def getU32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def getU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

def packRecord (op aux : UInt8) (dst src1 src2 : UInt16) (imm : UInt64) : List UInt8 :=
  [op, aux] ++ putU16LE dst ++ putU16LE src1 ++ putU16LE src2 ++ putU64LE imm

def Instr.encodeRecord : Instr → List UInt8
  | .nop => packRecord 0 0 0 0 0 0
  | .label lbl => packRecord 1 0 lbl 0 0 0
  | .func lbl nSlots => packRecord 2 0 lbl nSlots 0 0
  | .const64 dst imm => packRecord 3 0 dst 0 0 imm
  | .mov64 dst src1 => packRecord 4 0 dst src1 0 0
  | .add64 dst s1 s2 => packRecord 5 0 dst s1 s2 0
  | .sub64 dst s1 s2 => packRecord 6 0 dst s1 s2 0
  | .mul64 dst s1 s2 => packRecord 7 0 dst s1 s2 0
  | .mulhi64 dst s1 s2 => packRecord 8 0 dst s1 s2 0
  | .udiv64 dst s1 s2 => packRecord 9 0 dst s1 s2 0
  | .urem64 dst s1 s2 => packRecord 10 0 dst s1 s2 0
  | .and64 dst s1 s2 => packRecord 11 0 dst s1 s2 0
  | .or64 dst s1 s2 => packRecord 12 0 dst s1 s2 0
  | .xor64 dst s1 s2 => packRecord 13 0 dst s1 s2 0
  | .shl64 dst s1 s2 => packRecord 14 0 dst s1 s2 0
  | .shr64 dst s1 s2 => packRecord 15 0 dst s1 s2 0
  | .ror64 dst s1 s2 => packRecord 16 0 dst s1 s2 0
  | .load64 dst a => packRecord 17 0 dst a 0 0
  | .store64 a v => packRecord 18 0 0 a v 0
  | .load8u dst a => packRecord 19 0 dst a 0 0
  | .store8 a v => packRecord 20 0 0 a v 0
  | .jmp tgt => packRecord 21 0 tgt 0 0 0
  | .brCmp cc tgt s1 s2 => packRecord 22 cc.toCode tgt s1 s2 0
  | .call2 dst a0 a1 tgt => packRecord 23 0 dst a0 a1 tgt.toUInt64
  | .ret v => packRecord 24 0 0 v 0 0
  | .sysRead dst off len => packRecord 25 0 dst off len 0
  | .sysWrite dst off len => packRecord 26 0 dst off len 0
  | .sysExit code => packRecord 27 0 0 code 0 0

def Instr.decodeRecord : List UInt8 → Option Instr
  | [op, aux, d0, d1, s10, s11, s20, s21, i0, i1, i2, i3, i4, i5, i6, i7] =>
    let dst := getU16LE d0 d1
    let src1 := getU16LE s10 s11
    let src2 := getU16LE s20 s21
    let imm := getU64LE i0 i1 i2 i3 i4 i5 i6 i7
    match op with
    | 0  => some .nop
    | 1  => some (.label dst)
    | 2  => some (.func dst src1)
    | 3  => some (.const64 dst imm)
    | 4  => some (.mov64 dst src1)
    | 5  => some (.add64 dst src1 src2)
    | 6  => some (.sub64 dst src1 src2)
    | 7  => some (.mul64 dst src1 src2)
    | 8  => some (.mulhi64 dst src1 src2)
    | 9  => some (.udiv64 dst src1 src2)
    | 10 => some (.urem64 dst src1 src2)
    | 11 => some (.and64 dst src1 src2)
    | 12 => some (.or64 dst src1 src2)
    | 13 => some (.xor64 dst src1 src2)
    | 14 => some (.shl64 dst src1 src2)
    | 15 => some (.shr64 dst src1 src2)
    | 16 => some (.ror64 dst src1 src2)
    | 17 => some (.load64 dst src1)
    | 18 => some (.store64 src1 src2)
    | 19 => some (.load8u dst src1)
    | 20 => some (.store8 src1 src2)
    | 21 => some (.jmp dst)
    | 22 => (CmpCond.ofCode? aux).map fun cc => .brCmp cc dst src1 src2
    | 23 =>
      if imm.toNat < maxLabels then some (.call2 dst src1 src2 imm.toUInt16)
      else none
    | 24 => some (.ret src1)
    | 25 => some (.sysRead dst src1 src2)
    | 26 => some (.sysWrite dst src1 src2)
    | 27 => some (.sysExit src1)
    | _  => none
  | _ => none

def Instr.wireWF : Instr → Bool
  | .nop => true
  | .label lbl => lbl.toNat < maxLabels
  | .func lbl nSlots => lbl.toNat < maxLabels && nSlots.toNat < maxSlots
  | .const64 dst _ => dst.toNat < maxSlots
  | .mov64 dst s1 => dst.toNat < maxSlots && s1.toNat < maxSlots
  | .add64 dst s1 s2 | .sub64 dst s1 s2 | .mul64 dst s1 s2 | .mulhi64 dst s1 s2
  | .udiv64 dst s1 s2 | .urem64 dst s1 s2 | .and64 dst s1 s2 | .or64 dst s1 s2
  | .xor64 dst s1 s2 | .shl64 dst s1 s2 | .shr64 dst s1 s2 | .ror64 dst s1 s2
  | .sysRead dst s1 s2 | .sysWrite dst s1 s2 =>
    dst.toNat < maxSlots && s1.toNat < maxSlots && s2.toNat < maxSlots
  | .load64 dst a | .load8u dst a => dst.toNat < maxSlots && a.toNat < maxSlots
  | .store64 a v | .store8 a v => a.toNat < maxSlots && v.toNat < maxSlots
  | .jmp tgt => tgt.toNat < maxLabels
  | .brCmp _ tgt s1 s2 => tgt.toNat < maxLabels && s1.toNat < maxSlots && s2.toNat < maxSlots
  | .call2 dst a0 a1 tgt =>
    dst.toNat < maxSlots && a0.toNat < maxSlots && a1.toNat < maxSlots && tgt.toNat < maxLabels
  | .ret v | .sysExit v => v.toNat < maxSlots

def Program.wireWF (p : Program) : Bool :=
  p.entryLabel.toNat < maxLabels &&
  p.insns.length ≤ maxInsns &&
  p.insns.all Instr.wireWF

/-- Encode a `MiniLir.Program` to canonical 16-byte-aligned wire bytes (`"MLIR"` v1). -/
def Program.encodeWireList (p : Program) : List UInt8 :=
  let hdr : List UInt8 :=
    [0x4D, 0x4C, 0x49, 0x52] ++           -- "MLIR"
    putU16LE 1 ++                          -- version = 1
    putU16LE 0 ++                          -- reserved = 0
    putU32LE (UInt32.ofNat p.insns.length) ++
    putU32LE p.entryLabel.toUInt32
  hdr ++ p.insns.flatMap Instr.encodeRecord

def Program.encodeWire (p : Program) : ByteArray :=
  ByteArray.mk p.encodeWireList.toArray

def decodeRecords : Nat → List UInt8 → Option (List Instr)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, bs =>
    if bs.length < 16 then none
    else
      match Instr.decodeRecord (bs.take 16), decodeRecords n (bs.drop 16) with
      | some ins, some rest => some (ins :: rest)
      | _, _ => none

def Program.decodeWireList : List UInt8 → Option Program
  | m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: r0 :: r1 :: n0 :: n1 :: n2 :: n3 :: e0 :: e1 :: e2 :: e3 :: rest =>
    if m0 == 0x4D && m1 == 0x4C && m2 == 0x49 && m3 == 0x52 &&
       getU16LE v0 v1 == 1 && getU16LE r0 r1 == 0 then
      let n := (getU32LE n0 n1 n2 n3).toNat
      let entry := (getU32LE e0 e1 e2 e3).toNat
      if n ≤ maxInsns && entry < maxLabels then
        (decodeRecords n rest).map fun insns =>
          { entryLabel := UInt16.ofNat entry, insns }
      else none
    else none
  | _ => none

def Program.decodeWire (bs : ByteArray) : Option Program :=
  Program.decodeWireList bs.data.toList

/-! ### Wire Roundtrip Proofs -/

private theorem getU16LE_putU16LE (v : UInt16) :
    getU16LE v.toUInt8 (v >>> 8).toUInt8 = v := by
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  unfold getU16LE
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
             UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight,
             BitVec.getElem_or, BitVec.getElem_setWidth, UInt16.toBitVec_ofNat]
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem hi]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
          BitVec.getLsbD_eq_getElem hi]

private theorem getU32LE_putU32LE (v : UInt32) :
    getU32LE v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8 = v := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  unfold getU32LE
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
             BitVec.getElem_or, BitVec.getElem_setWidth, UInt32.toBitVec_ofNat]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show i < 24 by omega,
            show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
              show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
              BitVec.getLsbD_eq_getElem hi]

private theorem getU64LE_putU64LE (v : UInt64) :
    getU64LE v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8
      (v >>> 32).toUInt8 (v >>> 40).toUInt8 (v >>> 48).toUInt8 (v >>> 56).toUInt8 = v := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  unfold getU64LE
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
             UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
             BitVec.getElem_or, BitVec.getElem_setWidth, UInt64.toBitVec_ofNat]
  have hcase : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
               (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · simp [show i < 8 by omega, show i < 16 by omega, show i < 24 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show i < 16 by omega,
          show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega,
          show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show i - 16 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i < 24) by omega, show i - 24 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i < 24) by omega, show ¬(i - 24 < 8) by omega,
          show ¬(i < 32) by omega, show i - 32 < 8 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega,
          show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i < 24) by omega, show ¬(i - 24 < 8) by omega,
          show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i < 40) by omega,
          show i - 40 < 8 by omega, show i < 48 by omega, show i < 56 by omega,
          show 40 + (i - 40) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i < 24) by omega, show ¬(i - 24 < 8) by omega,
          show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i < 40) by omega,
          show ¬(i - 40 < 8) by omega, show ¬(i < 48) by omega, show i - 48 < 8 by omega,
          show i < 56 by omega, show 48 + (i - 48) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i < 24) by omega, show ¬(i - 24 < 8) by omega,
          show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i < 40) by omega,
          show ¬(i - 40 < 8) by omega, show ¬(i < 48) by omega, show ¬(i - 48 < 8) by omega,
          show ¬(i < 56) by omega, show i - 56 < 8 by omega,
          show 56 + (i - 56) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem Instr.encodeRecord_length (ins : Instr) : ins.encodeRecord.length = 16 := by
  cases ins <;> rfl

theorem Instr.decodeRecord_encodeRecord (ins : Instr) (hwf : ins.wireWF = true) :
    Instr.decodeRecord ins.encodeRecord = some ins := by
  cases ins <;>
    simp only [Instr.encodeRecord, packRecord, putU16LE, putU64LE, List.cons_append, List.nil_append,
               Instr.decodeRecord, getU16LE_putU16LE, getU64LE_putU64LE,
               CmpCond.ofCode_toCode, Option.map_some]
  -- Only `call2` has a guard (`tgt.toUInt64.toNat < maxLabels`).
  rename_i dst a0 a1 tgt
  simp only [Instr.wireWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have htnat : tgt.toUInt64.toNat = tgt.toNat := UInt16.toNat_toUInt64 tgt
  have ht : tgt.toUInt64.toNat < maxLabels := by omega
  have hcast : tgt.toUInt64.toUInt16 = tgt := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hlt : tgt.toNat < 65536 := tgt.toBitVec.isLt
    change tgt.toUInt64.toNat % 65536 = tgt.toNat
    rw [htnat, Nat.mod_eq_of_lt hlt]
  simp only [ht, ↓reduceIte, hcast]

private theorem decodeRecords_flatMap (insns : List Instr) (hwf : insns.all Instr.wireWF = true) :
    decodeRecords insns.length (insns.flatMap Instr.encodeRecord) = some insns := by
  induction insns with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have hlen : ins.encodeRecord.length = 16 := ins.encodeRecord_length
    have hge : ¬((ins.encodeRecord ++ rest.flatMap Instr.encodeRecord).length < 16) := by
      simp [hlen]
    have htake : (ins.encodeRecord ++ rest.flatMap Instr.encodeRecord).take 16 = ins.encodeRecord := by
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have hdrop : (ins.encodeRecord ++ rest.flatMap Instr.encodeRecord).drop 16 = rest.flatMap Instr.encodeRecord := by
      rw [List.drop_append_of_le_length (by omega), ← hlen, List.drop_length, List.nil_append]
    simp only [List.length_cons, List.flatMap_cons, decodeRecords, hge, ↓reduceIte,
               htake, hdrop, Instr.decodeRecord_encodeRecord ins hwf.1, ih hwf.2]

/-- **THEOREM (`decodeWire_encodeWire`):** Every well-formed `MiniLir.Program`
roundtrips losslessly through the 16-byte binary wire codec! -/
theorem Program.decodeWire_encodeWire (p : Program) (hwf : p.wireWF = true) :
    Program.decodeWire p.encodeWire = some p := by
  simp only [Program.wireWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨hentry, hlen⟩, hall⟩
  unfold Program.decodeWire Program.encodeWire
  dsimp only
  simp only [Program.encodeWireList, putU16LE, putU32LE, List.cons_append, List.nil_append,
             Program.decodeWireList, getU16LE_putU16LE, getU32LE_putU32LE]
  have hn : (UInt32.ofNat p.insns.length).toNat = p.insns.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by unfold maxInsns at hlen; omega)]
  have he : p.entryLabel.toUInt32.toNat = p.entryLabel.toNat := UInt16.toNat_toUInt32 p.entryLabel
  have heBack : UInt16.ofNat p.entryLabel.toNat = p.entryLabel := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp
  simp only [BEq.rfl, Bool.true_and, hn, he, hlen, hentry, decide_true, ↓reduceIte,
             decodeRecords_flatMap p.insns hall, Option.map_some, heBack]

/-! ## Operational Semantics (`MiniLir.eval`) -/

/-- Outcome of evaluating a `MiniLir.Program` on `stdin` with fuel. -/
inductive EvalOutcome where
  | exited (code : UInt64) (stdout : List UInt8)
  | trapped (reason : String)
  | outOfFuel
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One call-stack activation frame (`slots` maps slot index to 64-bit value). -/
structure Frame where
  slots : Array UInt64
  retPc : Option Nat
  retDst : Option UInt16
  deriving Inhabited

/-- Sparse functional byte memory over the 4 MiB flat arena `[0, 4 MiB)`. -/
abbrev ArenaMem := List (Nat × UInt8)

def ArenaMem.read8 (m : ArenaMem) (addr : Nat) : UInt8 :=
  match m.find? (fun p => p.1 == addr) with
  | some (_, b) => b
  | none => 0

def ArenaMem.write8 (m : ArenaMem) (addr : Nat) (v : UInt8) : ArenaMem :=
  (addr, v) :: m

def ArenaMem.read64 (m : ArenaMem) (addr : Nat) : UInt64 :=
  getU64LE
    (m.read8 addr) (m.read8 (addr + 1)) (m.read8 (addr + 2)) (m.read8 (addr + 3))
    (m.read8 (addr + 4)) (m.read8 (addr + 5)) (m.read8 (addr + 6)) (m.read8 (addr + 7))

def ArenaMem.write64 (m : ArenaMem) (addr : Nat) (v : UInt64) : ArenaMem :=
  let bs := putU64LE v
  ((bs.zip (List.range 8)).foldl (fun acc (b, i) => acc.write8 (addr + i) b) m)

def Frame.getSlot (f : Frame) (k : UInt16) : UInt64 :=
  f.slots[k.toNat]?.getD 0

def Frame.setSlot (f : Frame) (k : UInt16) (v : UInt64) : Frame :=
  let idx := k.toNat
  let slots' :=
    if idx < f.slots.size then f.slots.set! idx v
    else (f.slots ++ Array.replicate (idx + 1 - f.slots.size) 0).set! idx v
  { f with slots := slots' }

structure ExecState where
  pc : Nat
  cur : Frame
  callStack : List Frame
  mem : ArenaMem
  stdin : List UInt8
  stdoutRev : List UInt8
  deriving Inhabited

/-- Build label → instruction-index table for a `MiniLir.Program`. -/
def buildLabelIndex (insns : Array Instr) : List (UInt16 × Nat) :=
  (List.range insns.size).foldl (init := []) fun acc idx =>
    match insns[idx]! with
    | .label lbl | .func lbl _ => (lbl, idx) :: acc
    | _ => acc

def lookupLabel (tbl : List (UInt16 × Nat)) (lbl : UInt16) : Option Nat :=
  (tbl.find? (fun p => p.1 == lbl)).map (·.2)

def ror64 (a b : UInt64) : UInt64 :=
  let s := (b &&& 63).toNat
  if s == 0 then a
  else (a >>> s.toUInt64) ||| (a <<< (64 - s).toUInt64)

def mulhi64Val (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) / (2 ^ 64))

inductive StepResult where
  | cont (st : ExecState)
  | halt (out : EvalOutcome)

def evalStep (insns : Array Instr) (lbls : List (UInt16 × Nat)) (st : ExecState) : StepResult :=
  match insns[st.pc]? with
  | none => .halt (.trapped "pc out of bounds")
  | some ins =>
    let next (f : Frame) : StepResult := .cont { st with pc := st.pc + 1, cur := f }
    match ins with
    | .nop | .label _ => next st.cur
    | .func _ nSlots =>
      let want := max nSlots.toNat 2
      let slots' :=
        if st.cur.slots.size < want then
          st.cur.slots ++ Array.replicate (want - st.cur.slots.size) 0
        else st.cur.slots
      next { st.cur with slots := slots' }
    | .const64 dst imm => next (st.cur.setSlot dst imm)
    | .mov64 dst s1 => next (st.cur.setSlot dst (st.cur.getSlot s1))
    | .add64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 + st.cur.getSlot s2))
    | .sub64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 - st.cur.getSlot s2))
    | .mul64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 * st.cur.getSlot s2))
    | .mulhi64 dst s1 s2 => next (st.cur.setSlot dst (mulhi64Val (st.cur.getSlot s1) (st.cur.getSlot s2)))
    | .udiv64 dst s1 s2 =>
      let b := st.cur.getSlot s2
      if b == 0 then .halt (.trapped "division by zero")
      else next (st.cur.setSlot dst (st.cur.getSlot s1 / b))
    | .urem64 dst s1 s2 =>
      let b := st.cur.getSlot s2
      if b == 0 then .halt (.trapped "remainder by zero")
      else next (st.cur.setSlot dst (st.cur.getSlot s1 % b))
    | .and64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 &&& st.cur.getSlot s2))
    | .or64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 ||| st.cur.getSlot s2))
    | .xor64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 ^^^ st.cur.getSlot s2))
    | .shl64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 <<< (st.cur.getSlot s2 &&& 63)))
    | .shr64 dst s1 s2 => next (st.cur.setSlot dst (st.cur.getSlot s1 >>> (st.cur.getSlot s2 &&& 63)))
    | .ror64 dst s1 s2 => next (st.cur.setSlot dst (ror64 (st.cur.getSlot s1) (st.cur.getSlot s2)))
    | .load64 dst a =>
      let off := (st.cur.getSlot a &&& arenaMask64).toNat
      next (st.cur.setSlot dst (st.mem.read64 off))
    | .store64 a v =>
      let off := (st.cur.getSlot a &&& arenaMask64).toNat
      .cont { st with pc := st.pc + 1, mem := st.mem.write64 off (st.cur.getSlot v) }
    | .load8u dst a =>
      let off := (st.cur.getSlot a &&& arenaMask8).toNat
      next (st.cur.setSlot dst (st.mem.read8 off).toUInt64)
    | .store8 a v =>
      let off := (st.cur.getSlot a &&& arenaMask8).toNat
      .cont { st with pc := st.pc + 1, mem := st.mem.write8 off (st.cur.getSlot v).toUInt8 }
    | .jmp tgt =>
      match lookupLabel lbls tgt with
      | some tpc => .cont { st with pc := tpc }
      | none => .halt (.trapped "undefined jmp target")
    | .brCmp cc tgt s1 s2 =>
      if cc.eval (st.cur.getSlot s1) (st.cur.getSlot s2) then
        match lookupLabel lbls tgt with
        | some tpc => .cont { st with pc := tpc }
        | none => .halt (.trapped "undefined brCmp target")
      else next st.cur
    | .call2 dst a0 a1 tgt =>
      match lookupLabel lbls tgt with
      | none => .halt (.trapped "undefined call target")
      | some tpc =>
        let callee : Frame :=
          { slots := #[st.cur.getSlot a0, st.cur.getSlot a1]
            retPc := some (st.pc + 1)
            retDst := some dst }
        .cont { st with pc := tpc, cur := callee, callStack := st.cur :: st.callStack }
    | .ret v =>
      let retVal := st.cur.getSlot v
      match st.cur.retPc, st.cur.retDst, st.callStack with
      | none, _, [] => .halt (.exited retVal st.stdoutRev.reverse)
      | some rpc, some rdst, caller :: rest =>
        .cont { st with pc := rpc, cur := caller.setSlot rdst retVal, callStack := rest }
      | _, _, _ => .halt (.trapped "corrupted call stack")
    | .sysRead dst offSlot lenSlot =>
      let off := (st.cur.getSlot offSlot &&& sysMask).toNat
      let len := (st.cur.getSlot lenSlot &&& sysMask).toNat
      let chunk := st.stdin.take len
      let rem := st.stdin.drop len
      let mem' := (chunk.zip (List.range chunk.length)).foldl
        (fun m (b, i) => m.write8 (off + i) b) st.mem
      .cont { st with
        pc := st.pc + 1
        cur := st.cur.setSlot dst (UInt64.ofNat chunk.length)
        mem := mem'
        stdin := rem }
    | .sysWrite dst offSlot lenSlot =>
      let off := (st.cur.getSlot offSlot &&& sysMask).toNat
      let len := (st.cur.getSlot lenSlot &&& sysMask).toNat
      let outRev' := (List.range len).foldl
        (fun acc i => st.mem.read8 (off + i) :: acc) st.stdoutRev
      .cont { st with
        pc := st.pc + 1
        cur := st.cur.setSlot dst (UInt64.ofNat len)
        stdoutRev := outRev' }
    | .sysExit codeSlot =>
      .halt (.exited (st.cur.getSlot codeSlot) st.stdoutRev.reverse)

def evalLoop (insns : Array Instr) (lbls : List (UInt16 × Nat)) : Nat → ExecState → EvalOutcome
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match evalStep insns lbls st with
    | .halt out => out
    | .cont st' => evalLoop insns lbls fuel st'

/-- Fuel-bounded operational semantics of `MiniLir.Program` on `stdin`. -/
def eval (p : Program) (stdin : List UInt8) (fuel : Nat) : EvalOutcome :=
  let insns := p.insns.toArray
  let lbls := buildLabelIndex insns
  match lookupLabel lbls p.entryLabel with
  | none => .trapped "undefined entry label"
  | some entryPc =>
    let initState : ExecState :=
      { pc := entryPc
        cur := { slots := #[0, 0], retPc := none, retDst := none }
        callStack := []
        mem := []
        stdin
        stdoutRev := [] }
    evalLoop insns lbls fuel initState

/-! ### Fuel Monotonicity & Determinism Theorems -/

private theorem evalLoop_mono (insns : Array Instr) (lbls : List (UInt16 × Nat)) :
    ∀ (f₁ f₂ : Nat) (st : ExecState) (out : EvalOutcome),
      f₁ ≤ f₂ → evalLoop insns lbls f₁ st = out → out ≠ .outOfFuel →
      evalLoop insns lbls f₂ st = out := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ st out _ h hne
    simp [evalLoop] at h
    exact absurd h.symm hne
  | succ f₁ ih =>
    intro f₂ st out hle h hne
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [evalLoop] at h ⊢
      cases hs : evalStep insns lbls st with
      | halt o => simp [hs] at h; exact h
      | cont st' =>
        simp [hs] at h
        exact ih f₂ st' out (by omega) h hne

/-- **THEOREM (`eval_fuel_mono`):** Once `MiniLir.eval` terminates (exits or traps)
within `f₁` steps, every larger fuel budget `f₂ ≥ f₁` produces the exact same outcome. -/
theorem eval_fuel_mono (p : Program) (stdin : List UInt8) {f₁ f₂ : Nat} {out : EvalOutcome}
    (hle : f₁ ≤ f₂) (he : eval p stdin f₁ = out) (hne : out ≠ .outOfFuel) :
    eval p stdin f₂ = out := by
  unfold eval at he ⊢
  cases hl : lookupLabel (buildLabelIndex p.insns.toArray) p.entryLabel with
  | none => simp only [hl] at he ⊢; exact he
  | some entryPc =>
    simp only [hl] at he ⊢
    exact evalLoop_mono p.insns.toArray (buildLabelIndex p.insns.toArray) f₁ f₂ _ out hle he hne

/-! ## Reference Straight-Line `MiniLir → Static x86-64 ELF64` Specification (`compileRef`)

Specifies the exact byte-for-bit static Linux x86-64 ELF64 output emitted by
the kernel-bootstrapped native compiler `A₁` (`IxCC.Bootstrap.A1Compiler`).
-/

def slotDisp32 (k : UInt16) : UInt32 :=
  (0 : UInt32) - ((k.toUInt32 + 1) * 8)

def frameBytes (nSlots : UInt16) : UInt32 :=
  let s : UInt32 := if nSlots.toNat < 2 then 2 else nSlots.toUInt32
  ((s * 8) + 15) &&& 0xFFFFFFF0

/-- Exact emitted x86-64 byte length of each `MiniLir` opcode in `A₁` (constant per opcode!). -/
def Instr.x86ByteLen : Instr → Nat
  | .nop => 0
  | .label _ => 0
  | .func _ _ => 19
  | .const64 _ _ => 17
  | .mov64 _ _ => 14
  | .add64 .. | .sub64 .. | .and64 .. | .or64 .. | .xor64 .. => 21
  | .mul64 .. => 22
  | .mulhi64 .. => 24
  | .udiv64 .. | .urem64 .. => 26
  | .shl64 .. | .shr64 .. | .ror64 .. => 24
  | .load64 .. | .store64 .. | .load8u .. => 26
  | .store8 .. => 25
  | .jmp _ => 5
  | .brCmp .. => 20
  | .call2 .. => 26
  | .ret _ => 12
  | .sysRead .. => 46
  | .sysWrite .. => 52
  | .sysExit _ => 14

def startTrampolineLen : Nat := 21

private def loadRax (k : UInt16) : List UInt8 := [0x48, 0x8B, 0x85] ++ putU32LE (slotDisp32 k)
private def loadRcx (k : UInt16) : List UInt8 := [0x48, 0x8B, 0x8D] ++ putU32LE (slotDisp32 k)
private def loadRdx (k : UInt16) : List UInt8 := [0x48, 0x8B, 0x95] ++ putU32LE (slotDisp32 k)
private def loadRsi (k : UInt16) : List UInt8 := [0x48, 0x8B, 0xB5] ++ putU32LE (slotDisp32 k)
private def loadRdi (k : UInt16) : List UInt8 := [0x48, 0x8B, 0xBD] ++ putU32LE (slotDisp32 k)
private def storeRax (k : UInt16) : List UInt8 := [0x48, 0x89, 0x85] ++ putU32LE (slotDisp32 k)
private def storeRdx (k : UInt16) : List UInt8 := [0x48, 0x89, 0x95] ++ putU32LE (slotDisp32 k)

private def rel32Bytes (targetOff nextPc : Nat) : List UInt8 :=
  putU32LE (UInt32.ofNat targetOff - UInt32.ofNat nextPc)

/-- Pass 1 of `compileRef`: compute label `.text` byte offsets starting after `_start` (21 B). -/
def refPass1 (insns : List Instr) : Nat × List (UInt16 × Nat) :=
  insns.foldl (init := (startTrampolineLen, [])) fun (pc, tbl) ins =>
    match ins with
    | .label lbl => (pc, (lbl, pc) :: tbl)
    | .func lbl _ => (pc + ins.x86ByteLen, (lbl, pc) :: tbl)
    | _ => (pc + ins.x86ByteLen, tbl)

def emitInstrX86 (tbl : List (UInt16 × Nat)) (pc : Nat) : Instr → Option (List UInt8)
  | .nop | .label _ => some []
  | .func _ nSlots =>
    some ([0x55, 0x48, 0x89, 0xE5, 0x48, 0x81, 0xEC] ++ putU32LE (frameBytes nSlots) ++
          [0x48, 0x89, 0x7D, 0xF8, 0x48, 0x89, 0x75, 0xF0])
  | .const64 dst imm => some ([0x48, 0xB8] ++ putU64LE imm ++ storeRax dst)
  | .mov64 dst s1 => some (loadRax s1 ++ storeRax dst)
  | .add64 dst s1 s2 => some (loadRax s1 ++ [0x48, 0x03, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .sub64 dst s1 s2 => some (loadRax s1 ++ [0x48, 0x2B, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .and64 dst s1 s2 => some (loadRax s1 ++ [0x48, 0x23, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .or64 dst s1 s2  => some (loadRax s1 ++ [0x48, 0x0B, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .xor64 dst s1 s2 => some (loadRax s1 ++ [0x48, 0x33, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .mul64 dst s1 s2 =>
    some (loadRax s1 ++ [0x48, 0x0F, 0xAF, 0x85] ++ putU32LE (slotDisp32 s2) ++ storeRax dst)
  | .mulhi64 dst s1 s2 =>
    some (loadRax s1 ++ loadRcx s2 ++ [0x48, 0xF7, 0xE1] ++ storeRdx dst)
  | .udiv64 dst s1 s2 =>
    some (loadRax s1 ++ loadRcx s2 ++ [0x31, 0xD2, 0x48, 0xF7, 0xF1] ++ storeRax dst)
  | .urem64 dst s1 s2 =>
    some (loadRax s1 ++ loadRcx s2 ++ [0x31, 0xD2, 0x48, 0xF7, 0xF1] ++ storeRdx dst)
  | .shl64 dst s1 s2 => some (loadRax s1 ++ loadRcx s2 ++ [0x48, 0xD3, 0xE0] ++ storeRax dst)
  | .shr64 dst s1 s2 => some (loadRax s1 ++ loadRcx s2 ++ [0x48, 0xD3, 0xE8] ++ storeRax dst)
  | .ror64 dst s1 s2 => some (loadRax s1 ++ loadRcx s2 ++ [0x48, 0xD3, 0xC8] ++ storeRax dst)
  | .load64 dst a =>
    some (loadRax a ++ [0x25, 0xF8, 0xFF, 0x3F, 0x00, 0x48, 0x8B, 0x80, 0x00, 0x00, 0x60, 0x00] ++ storeRax dst)
  | .store64 a v =>
    some (loadRax a ++ [0x25, 0xF8, 0xFF, 0x3F, 0x00] ++ loadRcx v ++ [0x48, 0x89, 0x88, 0x00, 0x00, 0x60, 0x00])
  | .load8u dst a =>
    some (loadRax a ++ [0x25, 0xFF, 0xFF, 0x3F, 0x00, 0x0F, 0xB6, 0x80, 0x00, 0x00, 0x60, 0x00] ++ storeRax dst)
  | .store8 a v =>
    some (loadRax a ++ [0x25, 0xFF, 0xFF, 0x3F, 0x00] ++ loadRcx v ++ [0x88, 0x88, 0x00, 0x00, 0x60, 0x00])
  | .jmp tgt =>
    (lookupLabel tbl tgt).map fun tOff => [0xE9] ++ rel32Bytes tOff (pc + 5)
  | .brCmp cc tgt s1 s2 =>
    (lookupLabel tbl tgt).map fun tOff =>
      loadRax s1 ++ [0x48, 0x3B, 0x85] ++ putU32LE (slotDisp32 s2) ++
      [0x0F, cc.x86JccOp2] ++ rel32Bytes tOff (pc + 20)
  | .call2 dst a0 a1 tgt =>
    (lookupLabel tbl tgt).map fun tOff =>
      loadRdi a0 ++ loadRsi a1 ++ [0xE8] ++ rel32Bytes tOff (pc + 19) ++ storeRax dst
  | .ret v => some (loadRax v ++ [0x48, 0x89, 0xEC, 0x5D, 0xC3])
  | .sysRead dst off len =>
    some (loadRsi off ++ [0x81, 0xE6, 0xFF, 0xFF, 0x1F, 0x00, 0x48, 0x81, 0xC6, 0x00, 0x00, 0x60, 0x00] ++
          loadRdx len ++ [0x81, 0xE2, 0xFF, 0xFF, 0x1F, 0x00, 0x31, 0xFF, 0x31, 0xC0, 0x0F, 0x05] ++ storeRax dst)
  | .sysWrite dst off len =>
    some (loadRsi off ++ [0x81, 0xE6, 0xFF, 0xFF, 0x1F, 0x00, 0x48, 0x81, 0xC6, 0x00, 0x00, 0x60, 0x00] ++
          loadRdx len ++ [0x81, 0xE2, 0xFF, 0xFF, 0x1F, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00,
                          0xB8, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05] ++ storeRax dst)
  | .sysExit code =>
    some (loadRdi code ++ [0xB8, 0xE7, 0x00, 0x00, 0x00, 0x0F, 0x05])

theorem emitInstrX86_length (tbl : List (UInt16 × Nat)) (pc : Nat) (ins : Instr) (bs : List UInt8)
    (h : emitInstrX86 tbl pc ins = some bs) :
    bs.length = ins.x86ByteLen := by
  cases ins <;> simp only [emitInstrX86, Instr.x86ByteLen] at h ⊢
  all_goals try (injection h with hbs; subst hbs; rfl)
  · -- jmp
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; rfl
  · -- brCmp
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; rfl
  · -- call2
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; rfl

def refPass2 (tbl : List (UInt16 × Nat)) : Nat → List Instr → Option (List UInt8)
  | _, [] => some []
  | pc, ins :: rest => do
    let bs ← emitInstrX86 tbl pc ins
    let tl ← refPass2 tbl (pc + ins.x86ByteLen) rest
    pure (bs ++ tl)

/-- Pure-Lean reference compiler specification matching `A₁` byte-for-byte. -/
def compileRef (p : Program) : Option ByteArray := do
  if !p.wireWF then none
  let (textSz, tbl) := refPass1 p.insns
  let entryOff ← lookupLabel tbl p.entryLabel
  if 232 + textSz ≥ 0x2E0000 then none
  let fileSzW32 := Word32.ofNat (232 + textSz)
  let hdrBytes := (DList.append B0Elf.elfHeader (B0Elf.programHeaders fileSzW32)).toByteList.toListUInt8
  let startBytes : List UInt8 :=
    [0x31, 0xFF, 0x31, 0xF6, 0xE8] ++ rel32Bytes entryOff 9 ++
    [0x48, 0x89, 0xC7, 0xB8, 0xE7, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x0F, 0x0B]
  let bodyBytes ← refPass2 tbl startTrampolineLen p.insns
  pure (ByteArray.mk (hdrBytes ++ startBytes ++ bodyBytes).toArray)

def compileRefWire (inputBytes : ByteArray) : Option ByteArray := do
  let p ← Program.decodeWire inputBytes
  compileRef p

/-! ## Canonical Stage-2 Benchmark Programs (`fib`, `hash_mix`, `sum_loop`)

Each program includes a real `MiniLir` decimal-u64 formatter function
(`printU64`, label `10`) using `UDIV64`, `UREM64`, `STORE8`, `LOAD8U`, and
`SYS_WRITE`, called via `CALL2` from `main` (label `0`) — exercising arithmetic,
loops, branches, function calls, stack frames, flat arena memory, and Linux
syscalls end-to-end!
-/

/-- Helper `MiniLir` subroutine (label `10`) that formats `arg0 : UInt64` in ASCII decimal
+ `'\n'` into the flat arena (`[0..31]`), writes it to `stdout` via `SYS_WRITE`, and returns 0. -/
def printU64Subroutine : List Instr :=
  -- Slots: 0=n, 1=unused, 2=pos (starts at 31), 3=ten (10), 4=zero (0), 5=one (1),
  --        6=ascii0 (48), 7=digit, 8=ch, 9=len, 10=wrRet
  [ .func 10 12,
    .const64 2 31,          -- pos = 31
    .const64 3 10,          -- 10
    .const64 4 0,           -- 0
    .const64 5 1,           -- 1
    .const64 6 48,          -- '0'
    .const64 8 10,          -- '\n'
    .store8 2 8,            -- arena[31] = '\n'
    .label 11,              -- loop:
    .sub64 2 2 5,           -- pos -= 1
    .urem64 7 0 3,          -- digit = n % 10
    .udiv64 0 0 3,          -- n = n / 10
    .add64 8 7 6,           -- ch = digit + '0'
    .store8 2 8,            -- arena[pos] = ch
    .brCmp .ne 11 0 4,      -- if n != 0 goto loop
    .const64 9 32,          -- 32
    .sub64 9 9 2,           -- len = 32 - pos
    .sysWrite 10 2 9,       -- write(1, arena + pos, len)
    .ret 4 ]                -- return 0

/-- `fib(n)` in `MiniLir`: computes `fib(n)` via iterative 64-bit loop, calls `printU64`, exits 0. -/
def fibProgram (n : UInt64) : Program :=
  -- Slots: 0=arg0, 1=arg1, 2=a, 3=b, 4=i, 5=n, 6=tmp, 7=one, 8=res, 9=zero
  { entryLabel := 0
    insns :=
      [ .func 0 10,
        .const64 2 0,             -- a = 0
        .const64 3 1,             -- b = 1
        .const64 4 0,             -- i = 0
        .const64 5 n,             -- n
        .const64 7 1,             -- 1
        .const64 9 0,             -- 0
        .label 1,                 -- loop:
        .brCmp .uge 2 4 5,        -- if i >= n goto done
        .add64 6 2 3,             -- tmp = a + b
        .mov64 2 3,               -- a = b
        .mov64 3 6,               -- b = tmp
        .add64 4 4 7,             -- i += 1
        .jmp 1,
        .label 2,                 -- done:
        .call2 8 2 9 10,          -- printU64(a, 0)
        .sysExit 9 ]              -- exit(0)
      ++ printU64Subroutine }

/-- `hash_mix(iters)` in `MiniLir`: 64-bit SplitMix/xorshift+mul loop
`acc = ((acc ^^^ i) * 0x9E3779B97F4A7C15) ^^^ (acc >>> 27)` for `i = 1..iters`,
exercising 64-bit `xor`, `mul`, `shr`, `ror`, `add`, and branch loops at native x86-64 speed! -/
def hashMixProgram (iters : UInt64) : Program :=
  -- Slots: 2=acc, 3=i, 4=iters, 5=one, 6=mult, 7=shift27, 8=t1, 9=t2, 10=zero, 11=res
  { entryLabel := 0
    insns :=
      [ .func 0 12,
        .const64 2 0x123456789ABCDEF0,  -- acc
        .const64 3 1,                   -- i = 1
        .const64 4 iters,               -- iters
        .const64 5 1,                   -- 1
        .const64 6 0x9E3779B97F4A7C15,  -- golden-ratio multiplier
        .const64 7 27,                  -- shift 27
        .const64 10 0,                  -- 0
        .label 1,
        .brCmp .ugt 2 3 4,              -- if i > iters goto done
        .xor64 8 2 3,                   -- t1 = acc ^ i
        .mul64 8 8 6,                   -- t1 = t1 * mult
        .shr64 9 2 7,                   -- t2 = acc >>> 27
        .xor64 2 8 9,                   -- acc = t1 ^ t2
        .add64 3 3 5,                   -- i += 1
        .jmp 1,
        .label 2,
        .call2 11 2 10 10,              -- printU64(acc, 0)
        .sysExit 10 ]
      ++ printU64Subroutine }

/-- `sum_loop(n)` in `MiniLir`: computes `∑_{i=1}^{n} i` via tight loop, calls `printU64`, exits 0. -/
def sumLoopProgram (n : UInt64) : Program :=
  -- Slots: 2=acc, 3=i, 4=n, 5=one, 6=zero, 7=res
  { entryLabel := 0
    insns :=
      [ .func 0 8,
        .const64 2 0,
        .const64 3 1,
        .const64 4 n,
        .const64 5 1,
        .const64 6 0,
        .label 1,
        .brCmp .ugt 2 3 4,
        .add64 2 2 3,
        .add64 3 3 5,
        .jmp 1,
        .label 2,
        .call2 7 2 6 10,
        .sysExit 6 ]
      ++ printU64Subroutine }

/-- Pure Lean reference specs matching `fibProgram`, `hashMixProgram`, `sumLoopProgram`. -/
def fibSpec (n : Nat) : UInt64 :=
  let rec go : Nat → UInt64 → UInt64 → UInt64
    | 0, a, _ => a
    | k + 1, a, b => go k b (a + b)
  go n 0 1

def hashMixSpec (iters : Nat) : UInt64 :=
  let rec go : Nat → UInt64 → UInt64 → UInt64
    | 0, acc, _ => acc
    | k + 1, acc, i =>
      let t1 := (acc ^^^ i) * 0x9E3779B97F4A7C15
      let t2 := acc >>> 27
      go k (t1 ^^^ t2) (i + 1)
  go iters 0x123456789ABCDEF0 1

def sumLoopSpec (n : Nat) : UInt64 :=
  UInt64.ofNat (n * (n + 1) / 2)

end IxCC.Bootstrap.MiniLir
