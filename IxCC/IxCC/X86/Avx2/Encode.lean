import IxCC.X86.Avx2.Syntax
import IxCC.X86.EncodeFields

/-!
# Verified VEX 2-Byte (`C5`) & 3-Byte (`C4`) Encoder for 256-bit AVX2 (`IxCC.X86.Avx2.Encode`)

Encodes all 22 `Avx2Instr` forms across all 16 `ymm0..ymm15` registers and arbitrary
`X86.MemAddr` addressing modes (reusing `IxCC.X86.Encode.memoryTail` for ModRM/SIB/disp):
- Emits canonical minimal 2-byte VEX (`0xC5`) whenever `map = 0F ∧ ¬w ∧ ¬x ∧ ¬b`
  (matching `gas`/`llvm-mc`/`objdump`, e.g., `vzeroupper = C5 F8 77`).
- Emits 3-byte VEX (`0xC4`) whenever `map ∈ {0F38, 0F3A}` or any of `w`/`x`/`b` is set
  (e.g., `ymm8..ymm15` in `rm`, `r8..r15` in SIB base/index, `vpshufb`, `vperm2i128`,
  `vpbroadcastd`).
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86
open IxCC.X86.Encode

/-! ## VEX Prefix Specification & Canonical 2-Byte / 3-Byte Encoding -/

/-- VEX opcode escape map (`mmmmm` field in 3-byte VEX `C4`). -/
inductive VexMap where
  | m0F   -- 00001b (1)
  | m0F38 -- 00010b (2)
  | m0F3A -- 00011b (3)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def VexMap.code : VexMap → Nat
  | .m0F => 1
  | .m0F38 => 2
  | .m0F3A => 3

def VexMap.ofCode? : Nat → Option VexMap
  | 1 => some .m0F
  | 2 => some .m0F38
  | 3 => some .m0F3A
  | _ => none

/-- VEX implied mandatory prefix (`pp` field). -/
inductive VexPP where
  | none -- 00b (0)
  | p66  -- 01b (1)
  | pF3  -- 10b (2)
  | pF2  -- 11b (3)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def VexPP.code : VexPP → Nat
  | .none => 0
  | .p66 => 1
  | .pF3 => 2
  | .pF2 => 3

def VexPP.ofCode? : Nat → Option VexPP
  | 0 => some .none
  | 1 => some .p66
  | 2 => some .pF3
  | 3 => some .pF2
  | _ => none

/-- Decoded / uninverted VEX prefix fields (Intel SDM Vol. 2A §2.3.5). -/
structure VexSpec where
  map : VexMap
  pp : VexPP
  l : Bool
  w : Bool := false
  r : Bool := false
  x : Bool := false
  b : Bool := false
  vvvv : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode a `VexSpec` using canonical minimal 2-byte `C5` when `map = 0F ∧ ¬w ∧ ¬x ∧ ¬b`,
else 3-byte `C4` with inverted `R/X/B/vvvv` bits. -/
def encodeVex (v : VexSpec) : List UInt8 :=
  let vvvvInv := 15 - (v.vvvv % 16)
  let lBit := if v.l then 4 else 0
  if v.map == .m0F && !v.w && !v.x && !v.b then
    let b1 := (if v.r then 0 else 128) + 8 * vvvvInv + lBit + v.pp.code
    [0xC5, UInt8.ofNat b1]
  else
    let b1 := (if v.r then 0 else 128) + (if v.x then 0 else 64) +
              (if v.b then 0 else 32) + v.map.code
    let b2 := (if v.w then 128 else 0) + 8 * vvvvInv + lBit + v.pp.code
    [0xC4, UInt8.ofNat b1, UInt8.ofNat b2]

/-! ## Instruction-Level AVX2 Encoder -/

/-- Encode a register-register 256-bit AVX2 instruction (`mod = 3`, optional trailing `imm8`). -/
def encodeRegReg (map : VexMap) (pp : VexPP) (opcode : UInt8)
    (regField : Nat) (regHi : Bool) (vvvv : Nat) (rm : Ymm)
    (imm? : Option UInt8 := none) : List UInt8 :=
  let vex := encodeVex {
    map, pp, l := true, w := false
    r := regHi, x := false, b := rm.hiBit, vvvv
  }
  let mrm := modRM 3 regField rm.loBit
  match imm? with
  | none => vex ++ [opcode, mrm]
  | some imm => vex ++ [opcode, mrm, imm]

/-- Encode a memory-operand 256-bit AVX2 instruction (`mod ≠ 3`, reusing `Encode.memoryTail`). -/
def encodeMem (map : VexMap) (pp : VexPP) (opcode : UInt8)
    (reg : Ymm) (addr : MemAddr) : List UInt8 :=
  let tail := memoryTail reg.loBit addr
  let vex := encodeVex {
    map, pp, l := true, w := false
    r := reg.hiBit, x := tail.rexX, b := tail.rexB, vvvv := 0
  }
  vex ++ [opcode] ++ tail.bytes

/-- Encode one `Avx2Instr` into its exact x86-64 VEX machine-code byte sequence. -/
def encode : Avx2Instr → List UInt8
  | .vmovdquRR dst src =>
      encodeRegReg .m0F .pF3 0x6F dst.loBit dst.hiBit 0 src
  | .vmovdquLoad dst addr =>
      encodeMem .m0F .pF3 0x6F dst addr
  | .vmovdquStore addr src =>
      encodeMem .m0F .pF3 0x7F src addr
  | .vmovdqaRR dst src =>
      encodeRegReg .m0F .p66 0x6F dst.loBit dst.hiBit 0 src
  | .vmovdqaLoad dst addr =>
      encodeMem .m0F .p66 0x6F dst addr
  | .vmovdqaStore addr src =>
      encodeMem .m0F .p66 0x7F src addr
  | .vpaddd dst src1 src2 =>
      encodeRegReg .m0F .p66 0xFE dst.loBit dst.hiBit src1.code src2
  | .vpaddq dst src1 src2 =>
      encodeRegReg .m0F .p66 0xD4 dst.loBit dst.hiBit src1.code src2
  | .vpsubd dst src1 src2 =>
      encodeRegReg .m0F .p66 0xFA dst.loBit dst.hiBit src1.code src2
  | .vpxor dst src1 src2 =>
      encodeRegReg .m0F .p66 0xEF dst.loBit dst.hiBit src1.code src2
  | .vpand dst src1 src2 =>
      encodeRegReg .m0F .p66 0xDB dst.loBit dst.hiBit src1.code src2
  | .vpor dst src1 src2 =>
      encodeRegReg .m0F .p66 0xEB dst.loBit dst.hiBit src1.code src2
  | .vpslldImm dst src imm =>
      encodeRegReg .m0F .p66 0x72 6 false dst.code src (some imm)
  | .vpsrldImm dst src imm =>
      encodeRegReg .m0F .p66 0x72 2 false dst.code src (some imm)
  | .vpsllqImm dst src imm =>
      encodeRegReg .m0F .p66 0x73 6 false dst.code src (some imm)
  | .vpsrlqImm dst src imm =>
      encodeRegReg .m0F .p66 0x73 2 false dst.code src (some imm)
  | .vpshufd dst src imm =>
      encodeRegReg .m0F .p66 0x70 dst.loBit dst.hiBit 0 src (some imm)
  | .vpshufb dst src1 src2 =>
      encodeRegReg .m0F38 .p66 0x00 dst.loBit dst.hiBit src1.code src2
  | .vperm2i128 dst src1 src2 imm =>
      encodeRegReg .m0F3A .p66 0x46 dst.loBit dst.hiBit src1.code src2 (some imm)
  | .vzeroupper =>
      encodeVex { map := .m0F, pp := .none, l := false, w := false, r := false, x := false, b := false, vvvv := 0 } ++ [0x77]
  | .vpbroadcastdRR dst src =>
      encodeRegReg .m0F38 .p66 0x58 dst.loBit dst.hiBit 0 src
  | .vpbroadcastdMem dst addr =>
      encodeMem .m0F38 .p66 0x58 dst addr
  | .vpaddb dst src1 src2 =>
      encodeRegReg .m0F .p66 0xFC dst.loBit dst.hiBit src1.code src2
  | .vpsubb dst src1 src2 =>
      encodeRegReg .m0F .p66 0xF8 dst.loBit dst.hiBit src1.code src2
  | .vpcmpeqb dst src1 src2 =>
      encodeRegReg .m0F .p66 0x74 dst.loBit dst.hiBit src1.code src2
  | .vpcmpgtb dst src1 src2 =>
      encodeRegReg .m0F .p66 0x64 dst.loBit dst.hiBit src1.code src2
  | .vpbroadcastbRR dst src =>
      encodeRegReg .m0F38 .p66 0x78 dst.loBit dst.hiBit 0 src
  | .vpbroadcastbMem dst addr =>
      encodeMem .m0F38 .p66 0x78 dst addr
  | .vpaddw dst src1 src2 =>
      encodeRegReg .m0F .p66 0xFD dst.loBit dst.hiBit src1.code src2
  | .vpmullw dst src1 src2 =>
      encodeRegReg .m0F .p66 0xD5 dst.loBit dst.hiBit src1.code src2

/-- Encode a sequence of `Avx2Instr` into a contiguous `ByteArray`. -/
def encodeSeq (ins : List Avx2Instr) : ByteArray :=
  ⟨(ins.flatMap encode).toArray⟩

end IxCC.X86.Avx2
