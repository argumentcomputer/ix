import IxCC.X86.Avx2.Syntax
import IxCC.X86.Table.Exec

/-!
# Exact Mathematical Semantics of 256-bit AVX2 Instructions (`IxCC.X86.Avx2.Semantics`)

Defines:
1. **`YmmRegisters`** (`ymm0..ymm15`) with clean SSE2 lower-128 interoperability
   (`projectToXmms`, `mergeLowerXmms`, `zeroAllUpper`).
2. **Exact mathematical vector semantics** matching Intel SDM Vol. 2A–2C for all 30 AVX2
   integer SIMD operations (`vmovdqu`, `vmovdqa` with 32-byte alignment check, `vpaddb`,
   `vpsubb`, `vpaddw`, `vpmullw`, `vpcmpeqb`, `vpcmpgtb`, `vpaddd`, `vpaddq`, `vpsubd`,
   `vpxor`, `vpand`, `vpor`, `vpslld`/`vpsrld`/`vpsllq`/`vpsrlq` with out-of-range shift
   zeroing, in-lane `vpshufd` and `vpshufb`, cross-lane `vperm2i128`, `vzeroupper`,
   `vpbroadcastb`, and `vpbroadcastd`).
3. **256-bit little-endian memory load/store (`read256?`, `write256?`)** over `X86.Memory`.
4. **`Avx2State`** extending `X86.Core` + `YmmRegisters` + `rip` + `flags`, and pure total
   executor `execInstr`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86

/-! ## `YmmRegisters` & SSE2 Lower-128 Interoperability -/

/-- Architectural 256-bit AVX2 register file mapping `ymm0..ymm15` to `Vec256`. -/
abbrev YmmRegisters := Ymm → Vec256

namespace YmmRegisters

def zero : YmmRegisters := fun _ => 0

def read (regs : YmmRegisters) (r : Ymm) : Vec256 := regs r

def set (regs : YmmRegisters) (r : Ymm) (v : Vec256) : YmmRegisters :=
  fun r' => if r' = r then v else regs r'

/-- Execute `vzeroupper`: zero bits `[128..255]` of all 16 `ymm` registers while preserving
every lower 128-bit SSE2 `xmm` register verbatim. -/
def zeroAllUpper (regs : YmmRegisters) : YmmRegisters :=
  fun r => zeroUpper (regs r)

/-- Project the lower 128 bits of `ymm0..ymm15` into `X86.XMMRegisters` (`xmm0..xmm15`). -/
def projectToXmms (regs : YmmRegisters) : XMMRegisters :=
  fun x => lo128 (regs (Ymm.ofXmm x))

/-- Synchronize lower 128-bit `XMMRegisters` into `YmmRegisters` while keeping upper 128 bits
(modeling legacy SSE2 write semantics where upper 128 bits are preserved). -/
def mergeLowerXmms (regs : YmmRegisters) (xmms : XMMRegisters) : YmmRegisters :=
  fun r => ofHalves128 (xmms r.toXmm) (hi128 (regs r))

theorem read_set_eq (regs : YmmRegisters) (r : Ymm) (v : Vec256) :
    (regs.set r v).read r = v := by
  simp [read, set]

theorem read_set_ne (regs : YmmRegisters) {r₁ r₂ : Ymm} (hne : r₂ ≠ r₁) (v : Vec256) :
    (regs.set r₁ v).read r₂ = regs.read r₂ := by
  simp [read, set, hne]

theorem projectToXmms_zeroAllUpper (regs : YmmRegisters) :
    regs.zeroAllUpper.projectToXmms = regs.projectToXmms := by
  funext x
  simp [projectToXmms, zeroAllUpper, lo128_zeroUpper]

theorem projectToXmms_mergeLowerXmms (regs : YmmRegisters) (xmms : XMMRegisters) :
    (regs.mergeLowerXmms xmms).projectToXmms = xmms := by
  funext x
  simp [projectToXmms, mergeLowerXmms, lo128_ofHalves128, Ymm.toXmm_ofXmm]

end YmmRegisters

/-! ## Exact Mathematical Vector Operations (Intel SDM Vol. 2A–2C) -/

/-- Packed 8×32-bit wrapping addition (`vpaddd`). -/
def vec256Add32 (a b : Vec256) : Vec256 :=
  ofLanes32 fun i => lane32 a i + lane32 b i

/-- Packed 4×64-bit wrapping addition (`vpaddq`). -/
def vec256Add64 (a b : Vec256) : Vec256 :=
  ofLanes64 fun i => lane64 a i + lane64 b i

/-- Packed 8×32-bit wrapping subtraction (`vpsubd`). -/
def vec256Sub32 (a b : Vec256) : Vec256 :=
  ofLanes32 fun i => lane32 a i - lane32 b i

/-- 256-bit bitwise XOR (`vpxor`). -/
def vec256Xor (a b : Vec256) : Vec256 := a ^^^ b

/-- 256-bit bitwise AND (`vpand`). -/
def vec256And (a b : Vec256) : Vec256 := a &&& b

/-- 256-bit bitwise OR (`vpor`). -/
def vec256Or (a b : Vec256) : Vec256 := a ||| b

/-- Single 32-bit lane logical shift left per Intel SDM: returns `0` when `imm ≥ 32`. -/
def shl32Lane (x : UInt32) (imm : UInt8) : UInt32 :=
  if imm.toNat < 32 then x <<< imm.toUInt32 else 0

/-- Single 32-bit lane logical shift right per Intel SDM: returns `0` when `imm ≥ 32`. -/
def shr32Lane (x : UInt32) (imm : UInt8) : UInt32 :=
  if imm.toNat < 32 then x >>> imm.toUInt32 else 0

/-- Single 64-bit lane logical shift left per Intel SDM: returns `0` when `imm ≥ 64`. -/
def shl64Lane (x : UInt64) (imm : UInt8) : UInt64 :=
  if imm.toNat < 64 then x <<< imm.toUInt64 else 0

/-- Single 64-bit lane logical shift right per Intel SDM: returns `0` when `imm ≥ 64`. -/
def shr64Lane (x : UInt64) (imm : UInt8) : UInt64 :=
  if imm.toNat < 64 then x >>> imm.toUInt64 else 0

/-- Packed 8×32-bit immediate logical shift left (`vpslld`). -/
def vec256Shl32 (a : Vec256) (imm : UInt8) : Vec256 :=
  ofLanes32 fun i => shl32Lane (lane32 a i) imm

/-- Packed 8×32-bit immediate logical shift right (`vpsrld`). -/
def vec256Shr32 (a : Vec256) (imm : UInt8) : Vec256 :=
  ofLanes32 fun i => shr32Lane (lane32 a i) imm

/-- Packed 4×64-bit immediate logical shift left (`vpsllq`). -/
def vec256Shl64 (a : Vec256) (imm : UInt8) : Vec256 :=
  ofLanes64 fun i => shl64Lane (lane64 a i) imm

/-- Packed 4×64-bit immediate logical shift right (`vpsrlq`). -/
def vec256Shr64 (a : Vec256) (imm : UInt8) : Vec256 :=
  ofLanes64 fun i => shr64Lane (lane64 a i) imm

/-- 2-bit lane selector for `vpshufd` (`imm8` bits `[2*slot+1 : 2*slot]`). -/
def shuf32Sel (imm : UInt8) (slot : Nat) : Nat :=
  (imm.toNat / (4 ^ slot)) % 4

/-- In-lane 4×32-bit shuffle (`vpshufd`): applies the same 4×2-bit `imm8` selector
independently to lanes `0..3` (low 128-bit half) and lanes `4..7` (high 128-bit half). -/
def vec256Shuf32 (a : Vec256) (imm : UInt8) : Vec256 :=
  ofLanes32 fun i =>
    let halfBase := if i.val < 4 then 0 else 4
    let slot := i.val % 4
    let sel := shuf32Sel imm slot
    lane32 a ⟨halfBase + sel, by
      have hsel : sel < 4 := Nat.mod_lt _ (by decide)
      have hhb : halfBase ≤ 4 := by dsimp only [halfBase]; split <;> omega
      omega⟩

/-- In-lane 16-byte shuffle (`vpshufb`): shuffles bytes `[0..15]` of `a` by control bytes
`[0..15]` of `ctrl`, and independently shuffles bytes `[16..31]` of `a` by control bytes
`[16..31]` of `ctrl`; sets output byte to `0` whenever bit 7 of the control byte is `1`. -/
def vec256ShufB (a ctrl : Vec256) : Vec256 :=
  ofLanes8 fun i =>
    let c := lane8 ctrl i
    if c.toNat ≥ 128 then
      0
    else
      let halfBase := if i.val < 16 then 0 else 16
      let idx := c.toNat % 16
      lane8 a ⟨halfBase + idx, by
        have hidx : idx < 16 := Nat.mod_lt _ (by decide)
        have hhb : halfBase ≤ 16 := by dsimp only [halfBase]; split <;> omega
        omega⟩

/-- Select one 128-bit half for `vperm2i128` given a 4-bit nibble `nib`:
- if bit 3 (`nib / 8 % 2 = 1`) is set: returns `0` (`Vec128`);
- otherwise selects `0 → lo128 a`, `1 → hi128 a`, `2 → lo128 b`, `3 → hi128 b`. -/
def perm2i128Select (a b : Vec256) (nib : Nat) : Vec128 :=
  if (nib / 8) % 2 == 1 then
    0
  else
    match nib % 4 with
    | 0 => lo128 a
    | 1 => hi128 a
    | 2 => lo128 b
    | _ => hi128 b

/-- Cross-lane 2×128-bit permutation (`vperm2i128`): low nibble `imm % 16` selects the low
128-bit half, high nibble `imm / 16` selects the high 128-bit half. -/
def vec256Perm2i128 (a b : Vec256) (imm : UInt8) : Vec256 :=
  ofHalves128
    (perm2i128Select a b (imm.toNat % 16))
    (perm2i128Select a b (imm.toNat / 16))

/-- Broadcast a single 32-bit word `w` into all 8×32-bit lanes (`vpbroadcastd`). -/
def vec256Broadcast32Word (w : UInt32) : Vec256 :=
  ofLanes32 fun _ => w

/-- Broadcast the lowest 32-bit lane of `a` into all 8×32-bit lanes (`vpbroadcastd ymm, xmm`). -/
def vec256Broadcast32 (a : Vec256) : Vec256 :=
  vec256Broadcast32Word (lane32 a 0)

/-- Packed 32×8-bit wrapping addition (`vpaddb`). -/
def vec256Add8 (a b : Vec256) : Vec256 :=
  ofLanes8 fun i => lane8 a i + lane8 b i

/-- Packed 32×8-bit wrapping subtraction (`vpsubb`). -/
def vec256Sub8 (a b : Vec256) : Vec256 :=
  ofLanes8 fun i => lane8 a i - lane8 b i

/-- Packed 32×8-bit equality comparison (`vpcmpeqb`): `0xFF` per equal byte, else `0x00`. -/
def vec256CmpEq8 (a b : Vec256) : Vec256 :=
  ofLanes8 fun i => if lane8 a i == lane8 b i then 0xFF else 0x00

/-- Packed 32×8-bit signed greater-than comparison (`vpcmpgtb`): `0xFF` where signed `a[i] > b[i]`, else `0x00`. -/
def vec256CmpGtS8 (a b : Vec256) : Vec256 :=
  ofLanes8 fun i => if (lane8 b i).toBitVec.slt (lane8 a i).toBitVec then 0xFF else 0x00

/-- Broadcast a single byte `b` into all 32 byte lanes (`vpbroadcastb`). -/
def vec256Broadcast8Byte (b : UInt8) : Vec256 :=
  ofLanes8 fun _ => b

/-- Broadcast the lowest byte of `a` into all 32 byte lanes (`vpbroadcastb ymm, xmm`). -/
def vec256Broadcast8 (a : Vec256) : Vec256 :=
  vec256Broadcast8Byte (lane8 a 0)

/-- Packed 16×16-bit wrapping addition (`vpaddw`). -/
def vec256Add16 (a b : Vec256) : Vec256 :=
  ofLanes16 fun i => lane16 a i + lane16 b i

/-- Packed 16×16-bit low wrapping multiplication (`vpmullw`). -/
def vec256MulLo16 (a b : Vec256) : Vec256 :=
  ofLanes16 fun i => lane16 a i * lane16 b i

/-! ## 256-bit Little-Endian Memory Load / Store over `X86.Memory` -/

/-- Read 32 little-endian bytes from `m` at `addr` (checking readability of all 32 bytes). -/
def read256? (m : Memory) (addr : Word) : Except MemoryFault Vec256 :=
  if Memory.rangeAllowed m.readable addr 32 then
    .ok (ofLanes8 fun i => m.bytes (addr + UInt64.ofNat i.val))
  else
    .error { access := .read, address := addr, bytes := 32 }

/-- Write 32 little-endian bytes of `v` into `m` at `addr` (checking writability of all 32 bytes). -/
def writeBytes32 (m : Memory) (addr : Word) (v : Vec256) : Memory :=
  (List.finRange 32).foldl
    (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8 v i)) m

def write256? (m : Memory) (addr : Word) (v : Vec256) : Except MemoryFault Memory :=
  if Memory.rangeAllowed m.writable addr 32 then
    .ok (writeBytes32 m addr v)
  else
    .error { access := .write, address := addr, bytes := 32 }

/-- Read 4 little-endian bytes from `m` at `addr` for `vpbroadcastd ymm, dword ptr [addr]`. -/
def read32U? (m : Memory) (addr : Word) : Except MemoryFault UInt32 :=
  (m.read? .w32 addr).map UInt64.toUInt32

/-- Read 1 byte from `m` at `addr` for `vpbroadcastb ymm, byte ptr [addr]`. -/
def read8U? (m : Memory) (addr : Word) : Except MemoryFault UInt8 :=
  (m.read? .w8 addr).map UInt64.toUInt8

/-! ## Architectural `Avx2State` and Total Instruction Executor -/

/-- Faults raised by AVX2 instruction execution or decoding. -/
inductive Avx2Fault where
  | memory (fault : MemoryFault)
  /-- `#GP(0)` alignment fault on `vmovdqa` when `addr % 32 ≠ 0`. -/
  | unaligned32 (addr : Word)
  | decode (rip : Word)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Architectural state extending `X86.Core` with the 256-bit `YmmRegisters`, `rip`, and `flags`. -/
structure Avx2State where
  core : Core
  ymms : YmmRegisters := YmmRegisters.zero
  rip : Word := 0
  flags : ByteEval.Flags := {}

namespace Avx2State

def readYmm (st : Avx2State) (r : Ymm) : Vec256 :=
  st.ymms.read r

/-- Update `ymm[r] := v` and synchronize `core.xmms[r.toXmm] := lo128 v` so SSE2 and AVX2
views stay coherent. -/
def setYmm (st : Avx2State) (r : Ymm) (v : Vec256) : Avx2State :=
  { st with
    core := st.core.setXmm r.toXmm (lo128 v)
    ymms := st.ymms.set r v }

/-- Pure, deterministic architectural semantics of one `Avx2Instr` (does not modify `rip`,
all 16 GPRs, or `flags`). -/
def execInstr (ins : Avx2Instr) (st : Avx2State) : Except Avx2Fault Avx2State :=
  match ins with
  | .vmovdquRR dst src =>
      .ok (st.setYmm dst (st.readYmm src))
  | .vmovdquLoad dst addr => do
      let ea := addr.eval st.core
      let v ← (read256? st.core.memory ea).mapError Avx2Fault.memory
      pure (st.setYmm dst v)
  | .vmovdquStore addr src => do
      let ea := addr.eval st.core
      let m' ← (write256? st.core.memory ea (st.readYmm src)).mapError Avx2Fault.memory
      pure { st with core := { st.core with memory := m' } }
  | .vmovdqaRR dst src =>
      .ok (st.setYmm dst (st.readYmm src))
  | .vmovdqaLoad dst addr => do
      let ea := addr.eval st.core
      if ea.toNat % 32 != 0 then .error (.unaligned32 ea)
      else
        let v ← (read256? st.core.memory ea).mapError Avx2Fault.memory
        pure (st.setYmm dst v)
  | .vmovdqaStore addr src => do
      let ea := addr.eval st.core
      if ea.toNat % 32 != 0 then .error (.unaligned32 ea)
      else
        let m' ← (write256? st.core.memory ea (st.readYmm src)).mapError Avx2Fault.memory
        pure { st with core := { st.core with memory := m' } }
  | .vpaddd dst src1 src2 =>
      .ok (st.setYmm dst (vec256Add32 (st.readYmm src1) (st.readYmm src2)))
  | .vpaddq dst src1 src2 =>
      .ok (st.setYmm dst (vec256Add64 (st.readYmm src1) (st.readYmm src2)))
  | .vpsubd dst src1 src2 =>
      .ok (st.setYmm dst (vec256Sub32 (st.readYmm src1) (st.readYmm src2)))
  | .vpxor dst src1 src2 =>
      .ok (st.setYmm dst (vec256Xor (st.readYmm src1) (st.readYmm src2)))
  | .vpand dst src1 src2 =>
      .ok (st.setYmm dst (vec256And (st.readYmm src1) (st.readYmm src2)))
  | .vpor dst src1 src2 =>
      .ok (st.setYmm dst (vec256Or (st.readYmm src1) (st.readYmm src2)))
  | .vpslldImm dst src imm =>
      .ok (st.setYmm dst (vec256Shl32 (st.readYmm src) imm))
  | .vpsrldImm dst src imm =>
      .ok (st.setYmm dst (vec256Shr32 (st.readYmm src) imm))
  | .vpsllqImm dst src imm =>
      .ok (st.setYmm dst (vec256Shl64 (st.readYmm src) imm))
  | .vpsrlqImm dst src imm =>
      .ok (st.setYmm dst (vec256Shr64 (st.readYmm src) imm))
  | .vpshufd dst src imm =>
      .ok (st.setYmm dst (vec256Shuf32 (st.readYmm src) imm))
  | .vpshufb dst src1 src2 =>
      .ok (st.setYmm dst (vec256ShufB (st.readYmm src1) (st.readYmm src2)))
  | .vperm2i128 dst src1 src2 imm =>
      .ok (st.setYmm dst (vec256Perm2i128 (st.readYmm src1) (st.readYmm src2) imm))
  | .vzeroupper =>
      .ok { st with ymms := st.ymms.zeroAllUpper }
  | .vpbroadcastdRR dst src =>
      .ok (st.setYmm dst (vec256Broadcast32 (st.readYmm src)))
  | .vpbroadcastdMem dst addr => do
      let ea := addr.eval st.core
      let w ← (read32U? st.core.memory ea).mapError Avx2Fault.memory
      pure (st.setYmm dst (vec256Broadcast32Word w))
  | .vpaddb dst src1 src2 =>
      .ok (st.setYmm dst (vec256Add8 (st.readYmm src1) (st.readYmm src2)))
  | .vpsubb dst src1 src2 =>
      .ok (st.setYmm dst (vec256Sub8 (st.readYmm src1) (st.readYmm src2)))
  | .vpcmpeqb dst src1 src2 =>
      .ok (st.setYmm dst (vec256CmpEq8 (st.readYmm src1) (st.readYmm src2)))
  | .vpcmpgtb dst src1 src2 =>
      .ok (st.setYmm dst (vec256CmpGtS8 (st.readYmm src1) (st.readYmm src2)))
  | .vpbroadcastbRR dst src =>
      .ok (st.setYmm dst (vec256Broadcast8 (st.readYmm src)))
  | .vpbroadcastbMem dst addr => do
      let ea := addr.eval st.core
      let b ← (read8U? st.core.memory ea).mapError Avx2Fault.memory
      pure (st.setYmm dst (vec256Broadcast8Byte b))
  | .vpaddw dst src1 src2 =>
      .ok (st.setYmm dst (vec256Add16 (st.readYmm src1) (st.readYmm src2)))
  | .vpmullw dst src1 src2 =>
      .ok (st.setYmm dst (vec256MulLo16 (st.readYmm src1) (st.readYmm src2)))

end Avx2State

/-! ## Internal 128→256-Bit Pairing Helpers (Backend-Internal, No Surface `asm fn`)

Allows backend passes to pair two independent 128-bit SSE2 lane operations into a single
256-bit VEX `Avx2Instr` while preserving lane-wise semantics across both halves (`lo128`,
`hi128`), and to emit a `vzeroupper` transition boundary before returning to legacy SSE2 code. -/

/-- Binary lane-wise integer operations supported for internal 128→256-bit AVX2 pairing. -/
inductive PairBinOp where
  | add8 | sub8 | cmpEq8 | cmpGtS8
  | add16 | mulLo16
  | add32 | sub32 | add64
  | xor | and | or
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Lower an internal paired binary op to its exact 256-bit `Avx2Instr`. -/
def PairBinOp.toAvx2 (op : PairBinOp) (dst src1 src2 : Ymm) : Avx2Instr :=
  match op with
  | .add8 => .vpaddb dst src1 src2
  | .sub8 => .vpsubb dst src1 src2
  | .cmpEq8 => .vpcmpeqb dst src1 src2
  | .cmpGtS8 => .vpcmpgtb dst src1 src2
  | .add16 => .vpaddw dst src1 src2
  | .mulLo16 => .vpmullw dst src1 src2
  | .add32 => .vpaddd dst src1 src2
  | .sub32 => .vpsubd dst src1 src2
  | .add64 => .vpaddq dst src1 src2
  | .xor => .vpxor dst src1 src2
  | .and => .vpand dst src1 src2
  | .or => .vpor dst src1 src2

/-- Pure 256-bit semantic evaluation of a `PairBinOp`. -/
def PairBinOp.eval256 : PairBinOp → Vec256 → Vec256 → Vec256
  | .add8 => vec256Add8
  | .sub8 => vec256Sub8
  | .cmpEq8 => vec256CmpEq8
  | .cmpGtS8 => vec256CmpGtS8
  | .add16 => vec256Add16
  | .mulLo16 => vec256MulLo16
  | .add32 => vec256Add32
  | .sub32 => vec256Sub32
  | .add64 => vec256Add64
  | .xor => vec256Xor
  | .and => vec256And
  | .or => vec256Or

/-- Immediate lane-wise shift operations supported for internal 128→256-bit AVX2 pairing. -/
inductive PairShiftOp where
  | shl32 | shr32 | shl64 | shr64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Lower an internal paired immediate shift op to its exact 256-bit `Avx2Instr`. -/
def PairShiftOp.toAvx2 (op : PairShiftOp) (dst src : Ymm) (imm : UInt8) : Avx2Instr :=
  match op with
  | .shl32 => .vpslldImm dst src imm
  | .shr32 => .vpsrldImm dst src imm
  | .shl64 => .vpsllqImm dst src imm
  | .shr64 => .vpsrlqImm dst src imm

/-- Pure 256-bit semantic evaluation of a `PairShiftOp`. -/
def PairShiftOp.eval256 : PairShiftOp → Vec256 → UInt8 → Vec256
  | .shl32 => vec256Shl32
  | .shr32 => vec256Shr32
  | .shl64 => vec256Shl64
  | .shr64 => vec256Shr64

/-- Append `vzeroupper` at the exit of an internal 256-bit AVX2 micro-kernel sequence so
upper YMM state is cleanly cleared before returning to legacy SSE2 code. -/
def withZeroUpperExit (body : List Avx2Instr) : List Avx2Instr :=
  body ++ [.vzeroupper]

end IxCC.X86.Avx2
