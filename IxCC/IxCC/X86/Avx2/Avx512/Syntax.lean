import IxCC.X86.Avx2.Syntax

/-!
# Certified 512-bit AVX-512 ISA Syntax, `Zmm` Register File & Lane Views (`IxCC.X86.Avx2.Avx512.Syntax`)

Defines the 512-bit AVX-512 architectural register vocabulary (`Zmm`, `zmm0..zmm31`),
exact 512-bit vector representation (`Vec512 := BitVec 512`) with 8×64-bit, 16×32-bit,
32×16-bit, 64×8-bit, and 2×256-bit lane views + lower-128 SSE2 interoperability, and
the core AVX-512 integer SIMD instruction set (`Avx512Instr`) matching Mode `0x04` `.avx512`:
- Moves: `vmovdqu64` (reg/load/store), `vmovdqa64` (reg/load/store)
- Packed integer arithmetic: `vpaddq`, `vpsubq`, `vpaddd`, `vpsubd`, `vpaddb`, `vpsubb`
- Bitwise logic: `vpxorq`, `vpandq`, `vporq`
- Immediate shifts & single-instruction 64-bit rotate:
  `vpsllqImm`, `vpsrlqImm`, `vprorqImm`, `vpslldImm`, `vpsrldImm`
- Shuffles, broadcasts & upper-state hygiene:
  `vpshufb`, `vpbroadcastq` (reg/mem), `vpbroadcastd` (reg/mem), `vpbroadcastb` (reg/mem),
  `vzeroupper`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512

open IxCC.X86
open IxCC.X86.Avx2

/-! ## 512-bit `Zmm` Register File (`zmm0..zmm31`) -/

/-- The 32 architectural 512-bit AVX-512 vector registers (`zmm0..zmm31`). -/
inductive Zmm where
  | zmm0  | zmm1  | zmm2  | zmm3  | zmm4  | zmm5  | zmm6  | zmm7
  | zmm8  | zmm9  | zmm10 | zmm11 | zmm12 | zmm13 | zmm14 | zmm15
  | zmm16 | zmm17 | zmm18 | zmm19 | zmm20 | zmm21 | zmm22 | zmm23
  | zmm24 | zmm25 | zmm26 | zmm27 | zmm28 | zmm29 | zmm30 | zmm31
  deriving Repr, Inhabited

namespace Zmm

def all : List Zmm :=
  [ .zmm0,  .zmm1,  .zmm2,  .zmm3,  .zmm4,  .zmm5,  .zmm6,  .zmm7,
    .zmm8,  .zmm9,  .zmm10, .zmm11, .zmm12, .zmm13, .zmm14, .zmm15,
    .zmm16, .zmm17, .zmm18, .zmm19, .zmm20, .zmm21, .zmm22, .zmm23,
    .zmm24, .zmm25, .zmm26, .zmm27, .zmm28, .zmm29, .zmm30, .zmm31 ]

def code : Zmm → Nat
  | .zmm0  => 0  | .zmm1  => 1  | .zmm2  => 2  | .zmm3  => 3
  | .zmm4  => 4  | .zmm5  => 5  | .zmm6  => 6  | .zmm7  => 7
  | .zmm8  => 8  | .zmm9  => 9  | .zmm10 => 10 | .zmm11 => 11
  | .zmm12 => 12 | .zmm13 => 13 | .zmm14 => 14 | .zmm15 => 15
  | .zmm16 => 16 | .zmm17 => 17 | .zmm18 => 18 | .zmm19 => 19
  | .zmm20 => 20 | .zmm21 => 21 | .zmm22 => 22 | .zmm23 => 23
  | .zmm24 => 24 | .zmm25 => 25 | .zmm26 => 26 | .zmm27 => 27
  | .zmm28 => 28 | .zmm29 => 29 | .zmm30 => 30 | .zmm31 => 31

def ofCode? : Nat → Option Zmm
  | 0  => some .zmm0  | 1  => some .zmm1  | 2  => some .zmm2  | 3  => some .zmm3
  | 4  => some .zmm4  | 5  => some .zmm5  | 6  => some .zmm6  | 7  => some .zmm7
  | 8  => some .zmm8  | 9  => some .zmm9  | 10 => some .zmm10 | 11 => some .zmm11
  | 12 => some .zmm12 | 13 => some .zmm13 | 14 => some .zmm14 | 15 => some .zmm15
  | 16 => some .zmm16 | 17 => some .zmm17 | 18 => some .zmm18 | 19 => some .zmm19
  | 20 => some .zmm20 | 21 => some .zmm21 | 22 => some .zmm22 | 23 => some .zmm23
  | 24 => some .zmm24 | 25 => some .zmm25 | 26 => some .zmm26 | 27 => some .zmm27
  | 28 => some .zmm28 | 29 => some .zmm29 | 30 => some .zmm30 | 31 => some .zmm31
  | _  => none

/-- Low 3 register bits encoded in ModRM `reg` or `rm`. -/
def loBit (r : Zmm) : Nat := r.code % 8

/-- Bit 3 encoded (inverted) in EVEX `R` or `B`. -/
def hiBit (r : Zmm) : Bool := (r.code / 8) % 2 == 1

/-- Bit 4 encoded (inverted) in EVEX `R'`, `X` (when `mod = 3`), or `V'`. -/
def extBit (r : Zmm) : Bool := r.code / 16 == 1

/-- Low 4 register bits encoded (inverted) in EVEX `vvvv`. -/
def vvvv4 (r : Zmm) : Nat := r.code % 16

/-- Reconstruct a `Zmm` from EVEX `(ext, hi, low)` bits. -/
def ofBits (ext hi : Bool) (low : Nat) : Option Zmm :=
  if low < 8 then ofCode? ((if ext then 16 else 0) + (if hi then 8 else 0) + low) else none

/-- Reconstruct a `Zmm` from EVEX `(V', vvvv[3:0])` bits. -/
def ofVvvv (vp : Bool) (vvvv : Nat) : Option Zmm :=
  if vvvv < 16 then ofCode? ((if vp then 16 else 0) + vvvv) else none

/-- Map `zmm0..zmm15` to their lower 256-bit `Ymm` alias. -/
def toYmm? (r : Zmm) : Option Ymm := Ymm.ofCode? r.code

/-- Map `zmm0..zmm15` to their lower 128-bit `XMM` alias. -/
def toXmm? (r : Zmm) : Option XMM := (r.toYmm?).map Ymm.toXmm

/-- Lift a `Ymm` (`ymm0..ymm15`) to its 512-bit `Zmm` parent. -/
def ofYmm (y : Ymm) : Zmm :=
  (ofCode? y.code).getD .zmm0

def name (r : Zmm) : String := s!"zmm{r.code}"

theorem code_lt (r : Zmm) : r.code < 32 := by cases r <;> decide
theorem loBit_lt (r : Zmm) : r.loBit < 8 := by cases r <;> decide
theorem vvvv4_lt (r : Zmm) : r.vvvv4 < 16 := by cases r <;> decide
theorem ofCode_code (r : Zmm) : ofCode? r.code = some r := by cases r <;> rfl
theorem ofBits_ext_hi_lo (r : Zmm) : ofBits r.extBit r.hiBit r.loBit = some r := by cases r <;> rfl
theorem ofVvvv_ext_vvvv4 (r : Zmm) : ofVvvv r.extBit r.vvvv4 = some r := by cases r <;> rfl
theorem code_inj {a b : Zmm} (h : a.code = b.code) : a = b := by
  have ha := ofCode_code a
  have hb := ofCode_code b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)
theorem mem_all (r : Zmm) : r ∈ all := by cases r <;> simp [all]

end Zmm

instance : DecidableEq Zmm := fun a b =>
  if h : a.code = b.code then isTrue (Zmm.code_inj h)
  else isFalse fun hab => h (hab ▸ rfl)

instance : BEq Zmm := instBEqOfDecidableEq

/-! ## 512-bit Vector Representation & Lane Views (8×64, 16×32, 32×16, 64×8, 2×256) -/

/-- Exact 512-bit AVX-512 vector value. -/
abbrev Vec512 := BitVec 512

/-- Lower 256-bit lane (`ymm` alias, bits `[0..255]`). -/
def lo256 (v : Vec512) : Vec256 := v.extractLsb' 0 256

/-- Upper 256-bit lane (bits `[256..511]`). -/
def hi256 (v : Vec512) : Vec256 := v.extractLsb' 256 256

/-- Assemble a `Vec512` from lower 256-bit lane `lo` and upper 256-bit lane `hi`. -/
def ofHalves256 (lo hi : Vec256) : Vec512 := hi ++ lo

/-- Lower 128-bit lane (`xmm` alias, bits `[0..127]`). -/
def lo128Of512 (v : Vec512) : Vec128 := v.extractLsb' 0 128

/-- Zero bits `[128..511]` while preserving bits `[0..127]` (`vzeroupper`). -/
def zeroUpper128 (v : Vec512) : Vec512 :=
  ofHalves256 (zeroUpper (lo256 v)) 0

/-- Extract 128-bit lane `i ∈ {0..3}` (`bits [128*i .. 128*i + 127]`). -/
def lane128_512 (v : Vec512) (i : Fin 4) : Vec128 :=
  v.extractLsb' (128 * i.val) 128

/-- Assemble a `Vec512` from 4×128-bit lanes `f 0` (LSB) through `f 3` (MSB). -/
def ofLanes128_512 (f : Fin 4 → Vec128) : Vec512 :=
  concatLanes 128 4 f

/-- Extract 64-bit lane `i ∈ {0..7}` (`bits [64*i .. 64*i + 63]`). -/
def lane64_512 (v : Vec512) (i : Fin 8) : UInt64 :=
  UInt64.ofBitVec (v.extractLsb' (64 * i.val) 64)

/-- Assemble a `Vec512` from 8×64-bit lanes `f 0` (LSB) through `f 7` (MSB). -/
def ofLanes64_512 (f : Fin 8 → UInt64) : Vec512 :=
  concatLanes 64 8 (fun i => (f i).toBitVec)

/-- Extract 32-bit lane `i ∈ {0..15}` (`bits [32*i .. 32*i + 31]`). -/
def lane32_512 (v : Vec512) (i : Fin 16) : UInt32 :=
  UInt32.ofBitVec (v.extractLsb' (32 * i.val) 32)

/-- Assemble a `Vec512` from 16×32-bit lanes `f 0` (LSB) through `f 15` (MSB). -/
def ofLanes32_512 (f : Fin 16 → UInt32) : Vec512 :=
  concatLanes 32 16 (fun i => (f i).toBitVec)

/-- Extract 16-bit lane `i ∈ {0..31}` (`bits [16*i .. 16*i + 15]`). -/
def lane16_512 (v : Vec512) (i : Fin 32) : UInt16 :=
  UInt16.ofBitVec (v.extractLsb' (16 * i.val) 16)

/-- Assemble a `Vec512` from 32×16-bit lanes `f 0` (LSB) through `f 31` (MSB). -/
def ofLanes16_512 (f : Fin 32 → UInt16) : Vec512 :=
  concatLanes 16 32 (fun i => (f i).toBitVec)

/-- Extract byte `i ∈ {0..63}` (`bits [8*i .. 8*i + 7]`). -/
def lane8_512 (v : Vec512) (i : Fin 64) : UInt8 :=
  UInt8.ofBitVec (v.extractLsb' (8 * i.val) 8)

/-- Assemble a `Vec512` from 64 bytes `f 0` (LSB) through `f 63` (MSB). -/
def ofLanes8_512 (f : Fin 64 → UInt8) : Vec512 :=
  concatLanes 8 64 (fun i => (f i).toBitVec)

/-- Convert a `Vec512` to its 64 little-endian bytes. -/
def Vec512.toBytes (v : Vec512) : List UInt8 :=
  (List.finRange 64).map (lane8_512 v)

/-- Decode a 64-byte little-endian list into a `Vec512`. -/
def Vec512.ofBytes? (bs : List UInt8) : Option Vec512 :=
  if h : bs.length = 64 then
    some (ofLanes8_512 fun i => bs[i.val]'(by omega))
  else
    none

/-! ## Core Lane-View Projection Theorems -/

theorem lo256_ofHalves256 (lo hi : Vec256) : lo256 (ofHalves256 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [lo256, ofHalves256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add, hiLt, decide_true, Bool.true_and, ↓reduceIte]

theorem hi256_ofHalves256 (lo hi : Vec256) : hi256 (ofHalves256 lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [hi256, ofHalves256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hiLt, decide_true, Bool.true_and]
  have hnot : ¬ (256 + i < 256) := by omega
  simp [hnot]

theorem ofHalves256_lo_hi (v : Vec512) : ofHalves256 (lo256 v) (hi256 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [ofHalves256, lo256, hi256, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 256
  · simp [h]
  · have hsub : i - 256 < 256 := by omega
    have hadd : 256 + (i - 256) = i := by omega
    simp [h, hsub, hadd]

theorem lo128Of512_zeroUpper128 (v : Vec512) :
    lo128Of512 (zeroUpper128 v) = lo128Of512 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  have hi256Lt : i < 256 := by omega
  have hi128Lt : i < 128 := hiLt
  simp only [lo128Of512, zeroUpper128, ofHalves256, zeroUpper, ofHalves128, lo128, lo256,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hiLt, hi256Lt, decide_true, Bool.true_and, ↓reduceIte]

theorem hi256_zeroUpper128 (v : Vec512) : hi256 (zeroUpper128 v) = 0 :=
  hi256_ofHalves256 (zeroUpper (lo256 v)) 0

theorem hi128_lo256_zeroUpper128 (v : Vec512) : hi128 (lo256 (zeroUpper128 v)) = 0 := by
  rw [zeroUpper128, lo256_ofHalves256, hi128_zeroUpper]

theorem lane128_512_ofLanes128_512 (f : Fin 4 → Vec128) (k : Fin 4) :
    lane128_512 (ofLanes128_512 f) k = f k := by
  simpa [lane128_512, ofLanes128_512] using extractLsb'_concatLanes 128 4 f k

theorem lo128Of512_eq_lane128_0 (v : Vec512) :
    lo128Of512 v = lane128_512 v 0 := rfl

theorem lane64_512_ofLanes64_512 (f : Fin 8 → UInt64) (k : Fin 8) :
    lane64_512 (ofLanes64_512 f) k = f k := by
  apply UInt64.toBitVec_inj.mp
  simpa [lane64_512, ofLanes64_512] using extractLsb'_concatLanes 64 8 (fun i => (f i).toBitVec) k

theorem lane32_512_ofLanes32_512 (f : Fin 16 → UInt32) (k : Fin 16) :
    lane32_512 (ofLanes32_512 f) k = f k := by
  apply UInt32.toBitVec_inj.mp
  simpa [lane32_512, ofLanes32_512] using extractLsb'_concatLanes 32 16 (fun i => (f i).toBitVec) k

theorem lane16_512_ofLanes16_512 (f : Fin 32 → UInt16) (k : Fin 32) :
    lane16_512 (ofLanes16_512 f) k = f k := by
  apply UInt16.toBitVec_inj.mp
  simpa [lane16_512, ofLanes16_512] using extractLsb'_concatLanes 16 32 (fun i => (f i).toBitVec) k

theorem lane8_512_ofLanes8_512 (f : Fin 64 → UInt8) (k : Fin 64) :
    lane8_512 (ofLanes8_512 f) k = f k := by
  apply UInt8.toBitVec_inj.mp
  simpa [lane8_512, ofLanes8_512] using extractLsb'_concatLanes 8 64 (fun i => (f i).toBitVec) k

theorem ofLanes8_512_lane8_512 (v : Vec512) :
    ofLanes8_512 (lane8_512 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 8 < 64 := by omega
  have hb : j % 8 < 8 := Nat.mod_lt _ (by omega)
  have hl := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (j % 8))
    (lane8_512_ofLanes8_512 (lane8_512 v) ⟨j / 8, hk⟩)
  have heq : 8 * (j / 8) + j % 8 = j := by omega
  simpa [lane8_512, BitVec.getLsbD_extractLsb', hb, heq] using hl

/-! ## Core 512-bit AVX-512 Integer SIMD Instruction Syntax (`Avx512Instr`) -/

/-- Core 512-bit AVX-512 integer SIMD instructions (unmasked `k0`, `z = 0`, `b = 0`, `L'L = 10`).
Every memory-operand constructor uses `X86.MemAddr` (with EVEX compressed `disp8*N` or `disp32`). -/
inductive Avx512Instr where
  /-- `vmovdqu64 dst, src` (`EVEX.512.F3.0F.W1 6F /r`). -/
  | vmovdqu64RR (dst src : Zmm)
  /-- `vmovdqu64 dst, zmmword ptr [addr]` (`EVEX.512.F3.0F.W1 6F /r`, `disp8*64`). -/
  | vmovdqu64Load (dst : Zmm) (addr : MemAddr)
  /-- `vmovdqu64 zmmword ptr [addr], src` (`EVEX.512.F3.0F.W1 7F /r`, `disp8*64`). -/
  | vmovdqu64Store (addr : MemAddr) (src : Zmm)
  /-- `vmovdqa64 dst, src` (`EVEX.512.66.0F.W1 6F /r`). -/
  | vmovdqa64RR (dst src : Zmm)
  /-- `vmovdqa64 dst, zmmword ptr [addr]` (64-byte aligned; `EVEX.512.66.0F.W1 6F /r`). -/
  | vmovdqa64Load (dst : Zmm) (addr : MemAddr)
  /-- `vmovdqa64 zmmword ptr [addr], src` (64-byte aligned; `EVEX.512.66.0F.W1 7F /r`). -/
  | vmovdqa64Store (addr : MemAddr) (src : Zmm)
  /-- `vpaddq dst, src1, src2` (8×64-bit wrapping add; `EVEX.512.66.0F.W1 D4 /r`). -/
  | vpaddq (dst src1 src2 : Zmm)
  /-- `vpsubq dst, src1, src2` (8×64-bit wrapping sub; `EVEX.512.66.0F.W1 FB /r`). -/
  | vpsubq (dst src1 src2 : Zmm)
  /-- `vpaddd dst, src1, src2` (16×32-bit wrapping add; `EVEX.512.66.0F.W0 FE /r`). -/
  | vpaddd (dst src1 src2 : Zmm)
  /-- `vpsubd dst, src1, src2` (16×32-bit wrapping sub; `EVEX.512.66.0F.W0 FA /r`). -/
  | vpsubd (dst src1 src2 : Zmm)
  /-- `vpaddb dst, src1, src2` (64×8-bit wrapping add; `EVEX.512.66.0F.WIG FC /r`). -/
  | vpaddb (dst src1 src2 : Zmm)
  /-- `vpsubb dst, src1, src2` (64×8-bit wrapping sub; `EVEX.512.66.0F.WIG F8 /r`). -/
  | vpsubb (dst src1 src2 : Zmm)
  /-- `vpxorq dst, src1, src2` (512-bit bitwise XOR; `EVEX.512.66.0F.W1 EF /r`). -/
  | vpxorq (dst src1 src2 : Zmm)
  /-- `vpandq dst, src1, src2` (512-bit bitwise AND; `EVEX.512.66.0F.W1 DB /r`). -/
  | vpandq (dst src1 src2 : Zmm)
  /-- `vporq dst, src1, src2` (512-bit bitwise OR; `EVEX.512.66.0F.W1 EB /r`). -/
  | vporq (dst src1 src2 : Zmm)
  /-- `vpsllq dst, src, imm8` (8×64-bit logical shift left; `EVEX.512.66.0F.W1 73 /6 ib`). -/
  | vpsllqImm (dst src : Zmm) (imm : UInt8)
  /-- `vpsrlq dst, src, imm8` (8×64-bit logical shift right; `EVEX.512.66.0F.W1 73 /2 ib`). -/
  | vpsrlqImm (dst src : Zmm) (imm : UInt8)
  /-- `vprorq dst, src, imm8` (8×64-bit rotate right; `EVEX.512.66.0F.W1 72 /0 ib`). -/
  | vprorqImm (dst src : Zmm) (imm : UInt8)
  /-- `vpslld dst, src, imm8` (16×32-bit logical shift left; `EVEX.512.66.0F.W0 72 /6 ib`). -/
  | vpslldImm (dst src : Zmm) (imm : UInt8)
  /-- `vpsrld dst, src, imm8` (16×32-bit logical shift right; `EVEX.512.66.0F.W0 72 /2 ib`). -/
  | vpsrldImm (dst src : Zmm) (imm : UInt8)
  /-- `vpshufb dst, src1, src2` (4×16-byte in-lane shuffle; `EVEX.512.66.0F38.WIG 00 /r`). -/
  | vpshufb (dst src1 src2 : Zmm)
  /-- `vpbroadcastq dst, xmm(src)` (`EVEX.512.66.0F38.W1 59 /r`). -/
  | vpbroadcastqRR (dst src : Zmm)
  /-- `vpbroadcastq dst, qword ptr [addr]` (`EVEX.512.66.0F38.W1 59 /r`, `disp8*8`). -/
  | vpbroadcastqMem (dst : Zmm) (addr : MemAddr)
  /-- `vpbroadcastd dst, xmm(src)` (`EVEX.512.66.0F38.W0 58 /r`). -/
  | vpbroadcastdRR (dst src : Zmm)
  /-- `vpbroadcastd dst, dword ptr [addr]` (`EVEX.512.66.0F38.W0 58 /r`, `disp8*4`). -/
  | vpbroadcastdMem (dst : Zmm) (addr : MemAddr)
  /-- `vpbroadcastb dst, xmm(src)` (`EVEX.512.66.0F38.W0 78 /r`). -/
  | vpbroadcastbRR (dst src : Zmm)
  /-- `vpbroadcastb dst, byte ptr [addr]` (`EVEX.512.66.0F38.W0 78 /r`, `disp8*1`). -/
  | vpbroadcastbMem (dst : Zmm) (addr : MemAddr)
  /-- `vaesenc dst, src1, src2` (4×128-bit AES encryption round; `EVEX.512.66.0F38.W0 DC /r`).
  `src1` (`vvvv`) is the AES state and `src2` (`rm`) is the round key. -/
  | vaesenc (dst src1 src2 : Zmm)
  /-- `vpclmulqdq dst, src1, src2, imm8` (4×128-bit carry-less multiply;
  `EVEX.512.66.0F3A.W0 44 /r ib`). Bit 0 of `imm8` selects the qword from `src1` (`vvvv`);
  bit 4 (`0x10`) selects the qword from `src2` (`rm`). -/
  | vpclmulqdq (dst src1 src2 : Zmm) (imm : UInt8)
  /-- `vpmullq dst, src1, src2` (8×64-bit wrapping low multiply; `EVEX.512.66.0F38.W1 40 /r`). -/
  | vpmullq (dst src1 src2 : Zmm)
  /-- `vpermb dst, idx, src` (64×8-bit cross-lane byte permute; `EVEX.512.66.0F38.W0 8D /r`).
  Per Intel SDM `VPERMB zmm1, zmm2, zmm3`: `dst[byte i] := src[idx[byte i] & 0x3F]`
  where `idx = zmm2` (`vvvv`) and `src = zmm3` (`rm`). -/
  | vpermb (dst idx src : Zmm)
  /-- `vzeroupper` (zero bits `[128..511]` of `zmm0..zmm15` and leave `zmm16..zmm31` unchanged;
  `VEX.128.0F.WIG 77`, Intel SDM Vol. 2C). -/
  | vzeroupper
  deriving DecidableEq, Repr, Inhabited

instance : BEq Avx512Instr := instBEqOfDecidableEq

/-- Canonical-operand predicate ensuring memory forms have canonical ModRM/SIB addressing. -/
def Avx512Instr.canonical : Avx512Instr → Bool
  | .vmovdqu64Load _ addr | .vmovdqu64Store addr _
  | .vmovdqa64Load _ addr | .vmovdqa64Store addr _
  | .vpbroadcastqMem _ addr | .vpbroadcastdMem _ addr | .vpbroadcastbMem _ addr =>
      addr.canonical
  | _ => true

end IxCC.X86.Avx2.Avx512
