import IxCC.X86.Avx2.Avx512.Syntax
import IxCC.X86.Encode

/-!
# Verified 4-Byte EVEX (`0x62`) Encoder for 512-bit AVX-512 (`IxCC.X86.Avx2.Avx512.Encode`)

Encodes every `Avx512Instr` into its canonical Intel SDM 4-byte EVEX (`0x62 P0 P1 P2`)
prefix, opcode byte, ModRM/SIB/compressed-`disp8*N`/disp32 tail, and optional trailing `imm8`.
`vzeroupper` emits canonical 2-byte VEX `[0xC5, 0xF8, 0x77]`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512

open IxCC.X86
open IxCC.X86.Encode

/-! ## 4-Byte EVEX Prefix Encoder -/

inductive EvexMap where
  | m0F
  | m0F38
  | m0F3A
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def EvexMap.code : EvexMap → Nat
  | .m0F => 1
  | .m0F38 => 2
  | .m0F3A => 3

inductive EvexPP where
  | none
  | p66
  | pF3
  | pF2
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def EvexPP.code : EvexPP → Nat
  | .none => 0
  | .p66 => 1
  | .pF3 => 2
  | .pF2 => 3

structure EvexSpec where
  map : EvexMap
  pp : EvexPP
  w : Bool
  ll : Nat := 2
  z : Bool := false
  bcast : Bool := false
  r : Bool := false
  rp : Bool := false
  x : Bool := false
  b : Bool := false
  vvvv : Nat := 0
  vp : Bool := false
  aaa : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode a 4-byte EVEX prefix `[0x62, P0, P1, P2]`. -/
def encodeEvex (e : EvexSpec) : List UInt8 :=
  let p0 :=
    (if e.r then 0 else 128) +
    (if e.x then 0 else 64) +
    (if e.b then 0 else 32) +
    (if e.rp then 0 else 16) +
    (e.map.code % 8)
  let p1 :=
    (if e.w then 128 else 0) +
    8 * (15 - e.vvvv % 16) +
    4 +
    (e.pp.code % 4)
  let p2 :=
    (if e.z then 128 else 0) +
    32 * (e.ll % 4) +
    (if e.bcast then 16 else 0) +
    (if e.vp then 0 else 8) +
    (e.aaa % 8)
  [0x62, UInt8.ofNat p0, UInt8.ofNat p1, UInt8.ofNat p2]

/-! ## EVEX Memory Operand Tail (Compressed `disp8 * N` or `disp32`) -/

/-- Return the compressed signed byte if `d` is an exact multiple of `dispScale` in
`[-128 * dispScale, 127 * dispScale]` (mod `2^32`). -/
def evexDisp8Byte? (dispScale : Nat) (d : Imm32) : Option UInt8 :=
  if dispScale == 0 then none
  else
    let n := d.toNat
    if n % dispScale == 0 && n < 128 * dispScale then
      some (UInt8.ofNat (n / dispScale))
    else if (2 ^ 32 - n) % dispScale == 0 && 2 ^ 32 - n ≤ 128 * dispScale then
      some (UInt8.ofNat (256 - (2 ^ 32 - n) / dispScale))
    else
      none

def evexDispMode (dispScale : Nat) (baseLow : Nat) (d : Imm32) : Nat × List UInt8 :=
  if d == 0 && baseLow != 5 then (0, [])
  else match evexDisp8Byte? dispScale d with
    | some b => (1, [b])
    | none => (2, le 4 d.toUInt64)

structure EvexTail where
  rexX : Bool := false
  rexB : Bool := false
  bytes : List UInt8 := []

def evexMemoryTail (dispScale : Nat) (regField : Nat) (addr : MemAddr) : EvexTail :=
  let indexCode := addr.index.map indexRegCode
  let indexLow := match indexCode with
    | none => 4
    | some code => registerLow code
  let rexX := match indexCode with
    | none => false
    | some code => registerExtended code
  match addr.base with
  | none =>
      { rexX
        bytes := [modRM 0 regField 4, sib (scaleBits addr.scale) indexLow 5] ++
          le 4 addr.displacement.toUInt64 }
  | some base =>
      let baseCode := gprCode base
      let baseLow := registerLow baseCode
      let (mode, db) := evexDispMode dispScale baseLow addr.displacement
      if addr.index.isSome || baseLow == 4 then
        { rexX
          rexB := registerExtended baseCode
          bytes := [modRM mode regField 4, sib (scaleBits addr.scale) indexLow baseLow] ++ db }
      else
        { rexB := registerExtended baseCode
          bytes := modRM mode regField baseLow :: db }

/-! ## Instruction-Level EVEX Encoder -/

/-- Encode a register-register 512-bit EVEX instruction (`dst` in `R'|R|reg`, `src1` in
`V'|vvvv`, `src2` in `X|B|rm`). -/
def encodeRegReg (map : EvexMap) (pp : EvexPP) (w : Bool) (opcode : UInt8)
    (dst src1 src2 : Zmm) : List UInt8 :=
  let evex := encodeEvex {
    map, pp, w
    r := dst.hiBit, rp := dst.extBit
    x := src2.extBit, b := src2.hiBit
    vvvv := src1.vvvv4, vp := src1.extBit
  }
  evex ++ [opcode, modRM 3 dst.loBit src2.loBit]

/-- Encode a 3-register + `imm8` 512-bit EVEX instruction (`dst` in `R'|R|reg`, `src1` in
`V'|vvvv`, `src2` in `X|B|rm`, followed by `imm8`). -/
def encodeRegRegImm (map : EvexMap) (pp : EvexPP) (w : Bool) (opcode : UInt8)
    (dst src1 src2 : Zmm) (imm : UInt8) : List UInt8 :=
  encodeRegReg map pp w opcode dst src1 src2 ++ [imm]

/-- Encode a 1-source register-register EVEX instruction (`vvvv` unused -> `0`, `V' = 0`). -/
def encodeUnaryRR (map : EvexMap) (pp : EvexPP) (w : Bool) (opcode : UInt8)
    (dst src : Zmm) : List UInt8 :=
  let evex := encodeEvex {
    map, pp, w
    r := dst.hiBit, rp := dst.extBit
    x := src.extBit, b := src.hiBit
    vvvv := 0, vp := false
  }
  evex ++ [opcode, modRM 3 dst.loBit src.loBit]

/-- Encode a shift/rotate-by-`imm8` EVEX instruction (`dst` in `V'|vvvv`, `src` in `X|B|rm`,
`ModRM.reg = ext`). -/
def encodeShiftImm (map : EvexMap) (pp : EvexPP) (w : Bool) (opcode : UInt8) (ext : Nat)
    (dst src : Zmm) (imm : UInt8) : List UInt8 :=
  let evex := encodeEvex {
    map, pp, w
    r := false, rp := false
    x := src.extBit, b := src.hiBit
    vvvv := dst.vvvv4, vp := dst.extBit
  }
  evex ++ [opcode, modRM 3 ext src.loBit, imm]

/-- Encode a memory-operand 512-bit EVEX instruction with compressed displacement `dispScale`. -/
def encodeMem (dispScale : Nat) (map : EvexMap) (pp : EvexPP) (w : Bool) (opcode : UInt8)
    (reg : Zmm) (addr : MemAddr) : List UInt8 :=
  let tail := evexMemoryTail dispScale reg.loBit addr
  let evex := encodeEvex {
    map, pp, w
    r := reg.hiBit, rp := reg.extBit
    x := tail.rexX, b := tail.rexB
    vvvv := 0, vp := false
  }
  evex ++ [opcode] ++ tail.bytes

/-- Encode one `Avx512Instr` into exact x86-64 EVEX (or 2-byte VEX for `vzeroupper`) bytes. -/
def encode : Avx512Instr → List UInt8
  | .vmovdqu64RR dst src     => encodeUnaryRR .m0F .pF3 true  0x6F dst src
  | .vmovdqu64Load dst addr  => encodeMem 64  .m0F .pF3 true  0x6F dst addr
  | .vmovdqu64Store addr src => encodeMem 64  .m0F .pF3 true  0x7F src addr
  | .vmovdqa64RR dst src     => encodeUnaryRR .m0F .p66 true  0x6F dst src
  | .vmovdqa64Load dst addr  => encodeMem 64  .m0F .p66 true  0x6F dst addr
  | .vmovdqa64Store addr src => encodeMem 64  .m0F .p66 true  0x7F src addr
  | .vpaddq dst s1 s2        => encodeRegReg  .m0F .p66 true  0xD4 dst s1 s2
  | .vpsubq dst s1 s2        => encodeRegReg  .m0F .p66 true  0xFB dst s1 s2
  | .vpaddd dst s1 s2        => encodeRegReg  .m0F .p66 false 0xFE dst s1 s2
  | .vpsubd dst s1 s2        => encodeRegReg  .m0F .p66 false 0xFA dst s1 s2
  | .vpaddb dst s1 s2        => encodeRegReg  .m0F .p66 false 0xFC dst s1 s2
  | .vpsubb dst s1 s2        => encodeRegReg  .m0F .p66 false 0xF8 dst s1 s2
  | .vpxorq dst s1 s2        => encodeRegReg  .m0F .p66 true  0xEF dst s1 s2
  | .vpandq dst s1 s2        => encodeRegReg  .m0F .p66 true  0xDB dst s1 s2
  | .vporq  dst s1 s2        => encodeRegReg  .m0F .p66 true  0xEB dst s1 s2
  | .vpsllqImm dst src imm   => encodeShiftImm .m0F .p66 true  0x73 6 dst src imm
  | .vpsrlqImm dst src imm   => encodeShiftImm .m0F .p66 true  0x73 2 dst src imm
  | .vprorqImm dst src imm   => encodeShiftImm .m0F .p66 true  0x72 0 dst src imm
  | .vpslldImm dst src imm   => encodeShiftImm .m0F .p66 false 0x72 6 dst src imm
  | .vpsrldImm dst src imm   => encodeShiftImm .m0F .p66 false 0x72 2 dst src imm
  | .vpshufb dst s1 s2       => encodeRegReg  .m0F38 .p66 false 0x00 dst s1 s2
  | .vpbroadcastqRR dst src  => encodeUnaryRR .m0F38 .p66 true  0x59 dst src
  | .vpbroadcastqMem dst a   => encodeMem 8   .m0F38 .p66 true  0x59 dst a
  | .vpbroadcastdRR dst src  => encodeUnaryRR .m0F38 .p66 false 0x58 dst src
  | .vpbroadcastdMem dst a   => encodeMem 4   .m0F38 .p66 false 0x58 dst a
  | .vpbroadcastbRR dst src  => encodeUnaryRR .m0F38 .p66 false 0x78 dst src
  | .vpbroadcastbMem dst a   => encodeMem 1   .m0F38 .p66 false 0x78 dst a
  | .vaesenc dst s1 s2        => encodeRegReg    .m0F38 .p66 false 0xDC dst s1 s2
  | .vpclmulqdq dst s1 s2 imm => encodeRegRegImm .m0F3A .p66 false 0x44 dst s1 s2 imm
  | .vpmullq dst s1 s2        => encodeRegReg    .m0F38 .p66 true  0x40 dst s1 s2
  | .vpermb dst idx src       => encodeRegReg    .m0F38 .p66 false 0x8D dst idx src
  | .vzeroupper              => [0xC5, 0xF8, 0x77]

def encodeSeq (ins : List Avx512Instr) : ByteArray :=
  ⟨(ins.flatMap encode).toArray⟩

end IxCC.X86.Avx2.Avx512
