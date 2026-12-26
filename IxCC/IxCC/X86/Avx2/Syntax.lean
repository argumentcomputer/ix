import IxCC.X86.Basic

/-!
# Certified 256-bit AVX2 ISA Syntax, `Ymm` Register File & Lane Views (`IxCC.X86.Avx2.Syntax`)

Defines the 256-bit AVX2 architectural register vocabulary (`Ymm`, `ymm0..ymm15`),
exact 256-bit vector representation (`Vec256 := BitVec 256`) with 4×64-bit, 8×32-bit,
16×16-bit, 32×8-bit, and 2×128-bit lane views + SSE2 lower-128 interoperability, and the core
AVX2 integer SIMD instruction set (`Avx2Instr`):
- Moves: `vmovdqu` (reg/load/store), `vmovdqa` (reg/load/store)
- Packed integer arithmetic: `vpaddb`, `vpsubb`, `vpaddw`, `vpmullw`, `vpaddd`, `vpaddq`, `vpsubd`
- Packed integer comparisons: `vpcmpeqb`, `vpcmpgtb`
- Bitwise logic: `vpxor`, `vpand`, `vpor`
- Immediate shifts: `vpslld`, `vpsrld`, `vpsllq`, `vpsrlq`
- Shuffles, permutes, broadcasts & upper-state hygiene:
  `vpshufd`, `vpshufb`, `vperm2i128`, `vzeroupper`, `vpbroadcastb` (reg/mem), `vpbroadcastd` (reg/mem).
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86

/-! ## 256-bit `Ymm` Register File (`ymm0..ymm15`) -/

/-- The 16 architectural 256-bit AVX2 vector registers (`ymm0..ymm15`). -/
inductive Ymm where
  | ymm0 | ymm1 | ymm2 | ymm3
  | ymm4 | ymm5 | ymm6 | ymm7
  | ymm8 | ymm9 | ymm10 | ymm11
  | ymm12 | ymm13 | ymm14 | ymm15
  deriving Repr, Inhabited

namespace Ymm

def all : List Ymm :=
  [ .ymm0, .ymm1, .ymm2, .ymm3, .ymm4, .ymm5, .ymm6, .ymm7,
    .ymm8, .ymm9, .ymm10, .ymm11, .ymm12, .ymm13, .ymm14, .ymm15 ]

def code : Ymm → Nat
  | .ymm0 => 0  | .ymm1 => 1  | .ymm2 => 2  | .ymm3 => 3
  | .ymm4 => 4  | .ymm5 => 5  | .ymm6 => 6  | .ymm7 => 7
  | .ymm8 => 8  | .ymm9 => 9  | .ymm10 => 10 | .ymm11 => 11
  | .ymm12 => 12 | .ymm13 => 13 | .ymm14 => 14 | .ymm15 => 15

def ofCode? : Nat → Option Ymm
  | 0 => some .ymm0   | 1 => some .ymm1   | 2 => some .ymm2   | 3 => some .ymm3
  | 4 => some .ymm4   | 5 => some .ymm5   | 6 => some .ymm6   | 7 => some .ymm7
  | 8 => some .ymm8   | 9 => some .ymm9   | 10 => some .ymm10 | 11 => some .ymm11
  | 12 => some .ymm12 | 13 => some .ymm13 | 14 => some .ymm14 | 15 => some .ymm15
  | _ => none

/-- Low 3 register bits encoded in ModRM `reg` or `rm`. -/
def loBit (r : Ymm) : Nat := r.code % 8

/-- High register extension bit encoded (inverted) in VEX `R` or `B`. -/
def hiBit (r : Ymm) : Bool := decide (8 ≤ r.code)

/-- Reconstruct a `Ymm` register from VEX extension bit `ext` and 3-bit low field `low`. -/
def ofBits (ext : Bool) (low : Nat) : Option Ymm :=
  if low < 8 then ofCode? ((if ext then 8 else 0) + low) else none

/-- Map `Ymm` to its lower 128-bit SSE2 `XMM` alias. -/
def toXmm : Ymm → XMM
  | .ymm0 => .xmm0   | .ymm1 => .xmm1   | .ymm2 => .xmm2   | .ymm3 => .xmm3
  | .ymm4 => .xmm4   | .ymm5 => .xmm5   | .ymm6 => .xmm6   | .ymm7 => .xmm7
  | .ymm8 => .xmm8   | .ymm9 => .xmm9   | .ymm10 => .xmm10 | .ymm11 => .xmm11
  | .ymm12 => .xmm12 | .ymm13 => .xmm13 | .ymm14 => .xmm14 | .ymm15 => .xmm15

/-- Lift an SSE2 `XMM` register to its 256-bit `Ymm` parent. -/
def ofXmm : XMM → Ymm
  | .xmm0 => .ymm0   | .xmm1 => .ymm1   | .xmm2 => .ymm2   | .xmm3 => .ymm3
  | .xmm4 => .ymm4   | .xmm5 => .ymm5   | .xmm6 => .ymm6   | .xmm7 => .ymm7
  | .xmm8 => .ymm8   | .xmm9 => .ymm9   | .xmm10 => .ymm10 | .xmm11 => .ymm11
  | .xmm12 => .ymm12 | .xmm13 => .ymm13 | .xmm14 => .ymm14 | .xmm15 => .ymm15

def name (r : Ymm) : String :=
  s!"ymm{r.code}"

def xmmName (r : Ymm) : String :=
  s!"xmm{r.code}"

theorem code_lt (r : Ymm) : r.code < 16 := by
  cases r <;> decide

theorem loBit_lt (r : Ymm) : r.loBit < 8 := by
  cases r <;> decide

theorem ofCode_code (r : Ymm) : ofCode? r.code = some r := by
  cases r <;> rfl

theorem ofBits_hi_lo (r : Ymm) : ofBits r.hiBit r.loBit = some r := by
  cases r <;> rfl

theorem code_inj {a b : Ymm} (h : a.code = b.code) : a = b := by
  have ha := ofCode_code a
  have hb := ofCode_code b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

theorem ofXmm_toXmm (r : Ymm) : ofXmm r.toXmm = r := by
  cases r <;> rfl

theorem toXmm_ofXmm (r : XMM) : (ofXmm r).toXmm = r := by
  cases r <;> rfl

theorem mem_all (r : Ymm) : r ∈ all := by
  cases r <;> simp [all]

end Ymm

instance : DecidableEq Ymm := fun a b =>
  if h : a.code = b.code then isTrue (Ymm.code_inj h)
  else isFalse fun hab => h (hab ▸ rfl)

instance : BEq Ymm := instBEqOfDecidableEq

/-! ## 256-bit Vector Representation & Lane Views (4×64, 8×32, 32×8, 2×128) -/

/-- Exact 256-bit AVX2 vector value. -/
abbrev Vec256 := BitVec 256

/-- Lower 128-bit lane (SSE2 `xmm` alias, bits `[0..127]`). -/
def lo128 (v : Vec256) : Vec128 :=
  v.extractLsb' 0 128

/-- Upper 128-bit lane (bits `[128..255]`). -/
def hi128 (v : Vec256) : Vec128 :=
  v.extractLsb' 128 128

/-- Assemble a `Vec256` from lower 128-bit lane `lo` and upper 128-bit lane `hi`. -/
def ofHalves128 (lo hi : Vec128) : Vec256 :=
  hi ++ lo

/-- Zero the upper 128 bits while preserving the lower 128-bit SSE2 lane (`vzeroupper`). -/
def zeroUpper (v : Vec256) : Vec256 :=
  ofHalves128 (lo128 v) 0

/-- Pack `n` little-endian `w`-bit lanes (`f 0` at LSB, `f (n - 1)` at MSB) into `BitVec (n * w)`. -/
def concatLanes (w : Nat) : (n : Nat) → (Fin n → BitVec w) → BitVec (n * w)
  | 0, _ => (0#0).cast (Nat.zero_mul w).symm
  | n + 1, f =>
      ((f ⟨n, Nat.lt_succ_self n⟩) ++
        concatLanes w n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).cast
        (by rw [Nat.succ_mul, Nat.add_comm])

theorem extractLsb'_concatLanes (w : Nat) :
    ∀ (n : Nat) (f : Fin n → BitVec w) (k : Fin n),
      (concatLanes w n f).extractLsb' (w * k.val) w = f k
  | 0, _, k => nomatch k
  | n + 1, f, k => by
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [concatLanes, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
      by_cases hlt : k.val < n
      · have hmul : w * k.val + b < n * w := by
          have : k.val + 1 ≤ n := hlt
          have h1 : (k.val + 1) * w ≤ n * w := Nat.mul_le_mul_right w this
          rw [Nat.succ_mul, Nat.mul_comm] at h1
          omega
        simp only [hmul, ↓reduceIte]
        have ih := extractLsb'_concatLanes w n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩
        have hbit := congrArg (fun bv => bv.getLsbD b) ih
        simpa [BitVec.getLsbD_extractLsb', hb] using hbit
      · have heq : k.val = n := by omega
        have hnot : ¬ (w * k.val + b < n * w) := by
          rw [heq, Nat.mul_comm]; omega
        have hsub : w * k.val + b - n * w = b := by
          rw [heq, Nat.mul_comm]; omega
        have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext heq.symm
        simp [hnot, hsub, hfin]

/-- Extract 64-bit lane `i ∈ {0..3}` (`bits [64*i .. 64*i + 63]`). -/
def lane64 (v : Vec256) (i : Fin 4) : UInt64 :=
  UInt64.ofBitVec (v.extractLsb' (64 * i.val) 64)

/-- Assemble a `Vec256` from 4×64-bit lanes `f 0` (LSB) through `f 3` (MSB). -/
def ofLanes64 (f : Fin 4 → UInt64) : Vec256 :=
  concatLanes 64 4 (fun i => (f i).toBitVec)

/-- Extract 32-bit lane `i ∈ {0..7}` (`bits [32*i .. 32*i + 31]`). -/
def lane32 (v : Vec256) (i : Fin 8) : UInt32 :=
  UInt32.ofBitVec (v.extractLsb' (32 * i.val) 32)

/-- Assemble a `Vec256` from 8×32-bit lanes `f 0` (LSB) through `f 7` (MSB). -/
def ofLanes32 (f : Fin 8 → UInt32) : Vec256 :=
  concatLanes 32 8 (fun i => (f i).toBitVec)

/-- Extract 16-bit lane `i ∈ {0..15}` (`bits [16*i .. 16*i + 15]`). -/
def lane16 (v : Vec256) (i : Fin 16) : UInt16 :=
  UInt16.ofBitVec (v.extractLsb' (16 * i.val) 16)

/-- Assemble a `Vec256` from 16×16-bit lanes `f 0` (LSB) through `f 15` (MSB). -/
def ofLanes16 (f : Fin 16 → UInt16) : Vec256 :=
  concatLanes 16 16 (fun i => (f i).toBitVec)

/-- Extract byte `i ∈ {0..31}` (`bits [8*i .. 8*i + 7]`). -/
def lane8 (v : Vec256) (i : Fin 32) : UInt8 :=
  UInt8.ofBitVec (v.extractLsb' (8 * i.val) 8)

/-- Assemble a `Vec256` from 32 bytes `f 0` (LSB) through `f 31` (MSB). -/
def ofLanes8 (f : Fin 32 → UInt8) : Vec256 :=
  concatLanes 8 32 (fun i => (f i).toBitVec)

/-- Convert a `Vec256` to its 32 little-endian bytes (`[lane8 v 0, ..., lane8 v 31]`). -/
def Vec256.toBytes (v : Vec256) : List UInt8 :=
  (List.finRange 32).map (lane8 v)

/-- Decode a 32-byte little-endian list into a `Vec256`. -/
def Vec256.ofBytes? (bs : List UInt8) : Option Vec256 :=
  if h : bs.length = 32 then
    some (ofLanes8 fun i => bs[i.val]'(by omega))
  else
    none

/-! ## Core Lane-View Projection Theorems -/

theorem lo128_ofHalves128 (lo hi : Vec128) : lo128 (ofHalves128 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [lo128, ofHalves128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add, hiLt, decide_true, Bool.true_and, ↓reduceIte]

theorem hi128_ofHalves128 (lo hi : Vec128) : hi128 (ofHalves128 lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [hi128, ofHalves128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (128 + i < 128) := by omega
  have hsub : 128 + i - 128 = i := by omega
  simp [hiLt, hge, hsub]

theorem ofHalves128_lo_hi (v : Vec256) : ofHalves128 (lo128 v) (hi128 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [ofHalves128, lo128, hi128, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 128
  · simp [h]
  · have hsub : i - 128 < 128 := by omega
    have hadd : 128 + (i - 128) = i := by omega
    simp [h, hsub, hadd]

theorem lo128_zeroUpper (v : Vec256) : lo128 (zeroUpper v) = lo128 v :=
  lo128_ofHalves128 (lo128 v) 0

theorem hi128_zeroUpper (v : Vec256) : hi128 (zeroUpper v) = 0 :=
  hi128_ofHalves128 (lo128 v) 0

theorem lane64_ofLanes64 (f : Fin 4 → UInt64) (k : Fin 4) :
    lane64 (ofLanes64 f) k = f k := by
  apply UInt64.toBitVec_inj.mp
  simpa [lane64, ofLanes64] using extractLsb'_concatLanes 64 4 (fun i => (f i).toBitVec) k

theorem lane32_ofLanes32 (f : Fin 8 → UInt32) (k : Fin 8) :
    lane32 (ofLanes32 f) k = f k := by
  apply UInt32.toBitVec_inj.mp
  simpa [lane32, ofLanes32] using extractLsb'_concatLanes 32 8 (fun i => (f i).toBitVec) k

theorem lane16_ofLanes16 (f : Fin 16 → UInt16) (k : Fin 16) :
    lane16 (ofLanes16 f) k = f k := by
  apply UInt16.toBitVec_inj.mp
  simpa [lane16, ofLanes16] using extractLsb'_concatLanes 16 16 (fun i => (f i).toBitVec) k

theorem lane8_ofLanes8 (f : Fin 32 → UInt8) (k : Fin 32) :
    lane8 (ofLanes8 f) k = f k := by
  apply UInt8.toBitVec_inj.mp
  simpa [lane8, ofLanes8] using extractLsb'_concatLanes 8 32 (fun i => (f i).toBitVec) k

/-! ## Core 256-bit AVX2 Integer SIMD Instruction Syntax (`Avx2Instr`) -/

/-- Core 256-bit AVX2 integer SIMD instructions.
Every memory-operand constructor uses `X86.MemAddr` (ModRM/SIB/disp8/disp32 over all 16 GPRs). -/
inductive Avx2Instr where
  /-- `vmovdqu dst, src` (`VEX.256.F3.0F.WIG 6F /r`). -/
  | vmovdquRR (dst src : Ymm)
  /-- `vmovdqu dst, ymmword ptr [addr]` (`VEX.256.F3.0F.WIG 6F /r`). -/
  | vmovdquLoad (dst : Ymm) (addr : MemAddr)
  /-- `vmovdqu ymmword ptr [addr], src` (`VEX.256.F3.0F.WIG 7F /r`). -/
  | vmovdquStore (addr : MemAddr) (src : Ymm)
  /-- `vmovdqa dst, src` (`VEX.256.66.0F.WIG 6F /r`). -/
  | vmovdqaRR (dst src : Ymm)
  /-- `vmovdqa dst, ymmword ptr [addr]` (32-byte aligned; `VEX.256.66.0F.WIG 6F /r`). -/
  | vmovdqaLoad (dst : Ymm) (addr : MemAddr)
  /-- `vmovdqa ymmword ptr [addr], src` (32-byte aligned; `VEX.256.66.0F.WIG 7F /r`). -/
  | vmovdqaStore (addr : MemAddr) (src : Ymm)
  /-- `vpaddd dst, src1, src2` (8×32-bit wrapping add; `VEX.256.66.0F.WIG FE /r`). -/
  | vpaddd (dst src1 src2 : Ymm)
  /-- `vpaddq dst, src1, src2` (4×64-bit wrapping add; `VEX.256.66.0F.WIG D4 /r`). -/
  | vpaddq (dst src1 src2 : Ymm)
  /-- `vpsubd dst, src1, src2` (8×32-bit wrapping sub; `VEX.256.66.0F.WIG FA /r`). -/
  | vpsubd (dst src1 src2 : Ymm)
  /-- `vpxor dst, src1, src2` (256-bit bitwise XOR; `VEX.256.66.0F.WIG EF /r`). -/
  | vpxor (dst src1 src2 : Ymm)
  /-- `vpand dst, src1, src2` (256-bit bitwise AND; `VEX.256.66.0F.WIG DB /r`). -/
  | vpand (dst src1 src2 : Ymm)
  /-- `vpor dst, src1, src2` (256-bit bitwise OR; `VEX.256.66.0F.WIG EB /r`). -/
  | vpor (dst src1 src2 : Ymm)
  /-- `vpslld dst, src, imm8` (8×32-bit logical shift left; `VEX.256.66.0F.WIG 72 /6 ib`). -/
  | vpslldImm (dst src : Ymm) (imm : UInt8)
  /-- `vpsrld dst, src, imm8` (8×32-bit logical shift right; `VEX.256.66.0F.WIG 72 /2 ib`). -/
  | vpsrldImm (dst src : Ymm) (imm : UInt8)
  /-- `vpsllq dst, src, imm8` (4×64-bit logical shift left; `VEX.256.66.0F.WIG 73 /6 ib`). -/
  | vpsllqImm (dst src : Ymm) (imm : UInt8)
  /-- `vpsrlq dst, src, imm8` (4×64-bit logical shift right; `VEX.256.66.0F.WIG 73 /2 ib`). -/
  | vpsrlqImm (dst src : Ymm) (imm : UInt8)
  /-- `vpshufd dst, src, imm8` (in-lane 4×32 shuffle; `VEX.256.66.0F.WIG 70 /r ib`). -/
  | vpshufd (dst src : Ymm) (imm : UInt8)
  /-- `vpshufb dst, src1, src2` (in-lane 16×8 shuffle; `VEX.256.66.0F38.WIG 00 /r`). -/
  | vpshufb (dst src1 src2 : Ymm)
  /-- `vperm2i128 dst, src1, src2, imm8` (2×128 cross-lane permute; `VEX.256.66.0F3A.W0 46 /r ib`). -/
  | vperm2i128 (dst src1 src2 : Ymm) (imm : UInt8)
  /-- `vzeroupper` (zero bits `[128..255]` of all `ymm0..ymm15`; `VEX.128.0F.WIG 77`). -/
  | vzeroupper
  /-- `vpbroadcastd dst, src` (broadcast `lane32 src 0` to all 8 lanes; `VEX.256.66.0F38.W0 58 /r`). -/
  | vpbroadcastdRR (dst src : Ymm)
  /-- `vpbroadcastd dst, dword ptr [addr]` (`VEX.256.66.0F38.W0 58 /r`). -/
  | vpbroadcastdMem (dst : Ymm) (addr : MemAddr)
  /-- `vpaddb dst, src1, src2` (32×8-bit wrapping add; `VEX.256.66.0F.WIG FC /r`). -/
  | vpaddb (dst src1 src2 : Ymm)
  /-- `vpsubb dst, src1, src2` (32×8-bit wrapping sub; `VEX.256.66.0F.WIG F8 /r`). -/
  | vpsubb (dst src1 src2 : Ymm)
  /-- `vpcmpeqb dst, src1, src2` (32×8-bit equality compare; `VEX.256.66.0F.WIG 74 /r`). -/
  | vpcmpeqb (dst src1 src2 : Ymm)
  /-- `vpcmpgtb dst, src1, src2` (32×8-bit signed greater-than compare; `VEX.256.66.0F.WIG 64 /r`). -/
  | vpcmpgtb (dst src1 src2 : Ymm)
  /-- `vpbroadcastb dst, src` (broadcast `lane8 src 0` to all 32 bytes; `VEX.256.66.0F38.W0 78 /r`). -/
  | vpbroadcastbRR (dst src : Ymm)
  /-- `vpbroadcastb dst, byte ptr [addr]` (`VEX.256.66.0F38.W0 78 /r`). -/
  | vpbroadcastbMem (dst : Ymm) (addr : MemAddr)
  /-- `vpaddw dst, src1, src2` (16×16-bit wrapping add; `VEX.256.66.0F.WIG FD /r`). -/
  | vpaddw (dst src1 src2 : Ymm)
  /-- `vpmullw dst, src1, src2` (16×16-bit low wrapping multiply; `VEX.256.66.0F.WIG D5 /r`). -/
  | vpmullw (dst src1 src2 : Ymm)
  deriving DecidableEq, Repr, Inhabited

instance : BEq Avx2Instr := instBEqOfDecidableEq

/-- Whether any memory operand in `i` satisfies `MemAddr.canonical` (no unused SIB scale bits). -/
def Avx2Instr.canonical : Avx2Instr → Bool
  | .vmovdquLoad _ a | .vmovdquStore a _ | .vmovdqaLoad _ a | .vmovdqaStore a _
  | .vpbroadcastdMem _ a | .vpbroadcastbMem _ a => a.canonical
  | _ => true

/-- Normalize any memory operand in `i` so `i.normalize.canonical = true`. -/
def Avx2Instr.normalize : Avx2Instr → Avx2Instr
  | .vmovdquLoad d a => .vmovdquLoad d a.normalize
  | .vmovdquStore a s => .vmovdquStore a.normalize s
  | .vmovdqaLoad d a => .vmovdqaLoad d a.normalize
  | .vmovdqaStore a s => .vmovdqaStore a.normalize s
  | .vpbroadcastdMem d a => .vpbroadcastdMem d a.normalize
  | .vpbroadcastbMem d a => .vpbroadcastbMem d a.normalize
  | i => i

end IxCC.X86.Avx2
