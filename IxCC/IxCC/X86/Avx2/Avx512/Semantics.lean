import IxCC.X86.Avx2.Avx512.Syntax
import IxCC.X86.Avx2.Semantics
import IxCC.X86.Table.Rows

/-!
# Exact Mathematical Semantics of 512-bit AVX-512 Instructions (`IxCC.X86.Avx2.Avx512.Semantics`)

Defines:
1. The architectural 512-bit register file `ZmmRegisters` (`zmm0..zmm31`).
2. Pure 512-bit lane-wise vector operations matching Intel SDM Vol. 2:
   - 8×64-bit `vpaddq`, `vpsubq`, `vpsllq`, `vpsrlq`, single-instruction `vprorq`
   - 16×32-bit `vpaddd`, `vpsubd`, `vpslld`, `vpsrld`
   - 64×8-bit `vpaddb`, `vpsubb`, 4×16-byte in-lane `vpshufb`
   - 512-bit bitwise `vpxorq`, `vpandq`, `vporq`
   - Broadcasts `vpbroadcastq`, `vpbroadcastd`, `vpbroadcastb`.
3. 64-byte little-endian `read512?` / `write512?` memory operations over `X86.Memory`.
4. `Avx512State` and total deterministic `execInstr`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512

open IxCC.X86
open IxCC.X86.Avx2

/-! ## 512-bit Register File -/

abbrev ZmmRegisters := Zmm → Vec512

namespace ZmmRegisters

def zero : ZmmRegisters := fun _ => 0
def read (regs : ZmmRegisters) (r : Zmm) : Vec512 := regs r
def set (regs : ZmmRegisters) (r : Zmm) (v : Vec512) : ZmmRegisters :=
  fun r' => if r' == r then v else regs r'

/-- Zero bits `[128..511]` of `zmm0..zmm15` and leave `zmm16..zmm31` unchanged on `vzeroupper`
(Intel SDM Vol. 2C `VZEROUPPER`). -/
def zeroAllUpper128 (regs : ZmmRegisters) : ZmmRegisters :=
  fun r => if r.code < 16 then zeroUpper128 (regs r) else regs r

@[simp] theorem read_zero (r : Zmm) : zero.read r = 0 := rfl
@[simp] theorem read_set_eq (regs : ZmmRegisters) (r : Zmm) (v : Vec512) :
    (regs.set r v).read r = v := by simp [read, set]
theorem read_set_ne (regs : ZmmRegisters) {r₁ r₂ : Zmm} (hne : r₂ ≠ r₁) (v : Vec512) :
    (regs.set r₁ v).read r₂ = regs.read r₂ := by simp [read, set, hne]

end ZmmRegisters

/-! ## Pure 512-bit Vector Operations -/

def vec512Add64 (a b : Vec512) : Vec512 := ofLanes64_512 fun i => lane64_512 a i + lane64_512 b i
def vec512Sub64 (a b : Vec512) : Vec512 := ofLanes64_512 fun i => lane64_512 a i - lane64_512 b i
def vec512Add32 (a b : Vec512) : Vec512 := ofLanes32_512 fun i => lane32_512 a i + lane32_512 b i
def vec512Sub32 (a b : Vec512) : Vec512 := ofLanes32_512 fun i => lane32_512 a i - lane32_512 b i
def vec512Add8  (a b : Vec512) : Vec512 := ofLanes8_512  fun i => lane8_512 a i + lane8_512 b i
def vec512Sub8  (a b : Vec512) : Vec512 := ofLanes8_512  fun i => lane8_512 a i - lane8_512 b i

def vec512Xor (a b : Vec512) : Vec512 := a ^^^ b
def vec512And (a b : Vec512) : Vec512 := a &&& b
def vec512Or  (a b : Vec512) : Vec512 := a ||| b

/-- Single 64-bit lane rotate right per Intel SDM `VPRORQ` (`count := imm mod 64`). -/
def ror64Lane (x : UInt64) (imm : UInt8) : UInt64 :=
  let s := imm.toNat % 64
  if s == 0 then x
  else (x >>> UInt64.ofNat s) ||| (x <<< UInt64.ofNat (64 - s))

/-- Single 32-bit lane rotate right (`count := imm mod 32`). -/
def ror32Lane (x : UInt32) (imm : UInt8) : UInt32 :=
  let s := imm.toNat % 32
  if s == 0 then x
  else (x >>> UInt32.ofNat s) ||| (x <<< UInt32.ofNat (32 - s))

def vec512Shl64 (a : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes64_512 fun i => shl64Lane (lane64_512 a i) imm

def vec512Shr64 (a : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes64_512 fun i => shr64Lane (lane64_512 a i) imm

def vec512Ror64 (a : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes64_512 fun i => ror64Lane (lane64_512 a i) imm

def vec512Shl32 (a : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes32_512 fun i => shl32Lane (lane32_512 a i) imm

def vec512Shr32 (a : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes32_512 fun i => shr32Lane (lane32_512 a i) imm

/-- Four independent 16-byte in-lane shuffles (`VPSHUFB zmm`). Bit 7 of control byte zeroes output. -/
def vec512ShufB (a ctrl : Vec512) : Vec512 :=
  ofLanes8_512 fun i =>
    let c := lane8_512 ctrl i
    if c.toNat ≥ 128 then
      0
    else
      let halfBase := (i.val / 16) * 16
      let idx := c.toNat % 16
      lane8_512 a ⟨halfBase + idx, by
        have hidx : idx < 16 := Nat.mod_lt _ (by decide)
        have hhi : i.val < 64 := i.isLt
        omega⟩

def vec512Broadcast64Word (w : UInt64) : Vec512 := ofLanes64_512 fun _ => w
def vec512Broadcast64 (a : Vec512) : Vec512 := vec512Broadcast64Word (lane64_512 a 0)
def vec512Broadcast32Word (w : UInt32) : Vec512 := ofLanes32_512 fun _ => w
def vec512Broadcast32 (a : Vec512) : Vec512 := vec512Broadcast32Word (lane32_512 a 0)
def vec512Broadcast8Byte (b : UInt8) : Vec512 := ofLanes8_512 fun _ => b
def vec512Broadcast8 (a : Vec512) : Vec512 := vec512Broadcast8Byte (lane8_512 a 0)

/-- Four independent 128-bit AES encryption rounds (`VAESENC zmm`), reusing
`IxCC.X86.Table.aesEnc` so semantics match SSE2/AES-NI bit-for-bit. -/
def vec512AesEnc (state rk : Vec512) : Vec512 :=
  ofLanes128_512 fun i => Table.aesEnc (lane128_512 state i) (lane128_512 rk i)

/-- Four independent 128-bit carry-less multiplies (`VPCLMULQDQ zmm`), reusing
`IxCC.X86.Table.pclmulqdqOp` so semantics match SSE/PCLMULQDQ bit-for-bit. -/
def vec512Pclmulqdq (a b : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes128_512 fun i => Table.pclmulqdqOp (lane128_512 a i) (lane128_512 b i) imm.toUInt64

/-- Packed 8×64-bit wrapping low integer multiply (`VPMULLQ zmm`). -/
def vec512Mul64 (a b : Vec512) : Vec512 :=
  ofLanes64_512 fun i => lane64_512 a i * lane64_512 b i

/-- Full 64×8-bit cross-lane byte permute (`VPERMB zmm1, zmm2, zmm3`):
`dst[byte i] := src[idx[byte i] & 0x3F]`. -/
def vec512PermB (idx src : Vec512) : Vec512 :=
  ofLanes8_512 fun i =>
    lane8_512 src ⟨(lane8_512 idx i).toNat % 64, Nat.mod_lt _ (by decide)⟩

/-! ## 512-bit Little-Endian Memory Load / Store over `X86.Memory` -/

def read512? (m : Memory) (addr : Word) : Except MemoryFault Vec512 :=
  if Memory.rangeAllowed m.readable addr 64 then
    .ok (ofLanes8_512 fun i => m.bytes (addr + UInt64.ofNat i.val))
  else
    .error { access := .read, address := addr, bytes := 64 }

def writeBytes64 (m : Memory) (addr : Word) (v : Vec512) : Memory :=
  (List.finRange 64).foldl
    (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m

def write512? (m : Memory) (addr : Word) (v : Vec512) : Except MemoryFault Memory :=
  if Memory.rangeAllowed m.writable addr 64 then
    .ok (writeBytes64 m addr v)
  else
    .error { access := .write, address := addr, bytes := 64 }

def read64U? (m : Memory) (addr : Word) : Except MemoryFault UInt64 :=
  m.read? .w64 addr

/-! ## Architectural `Avx512State` and Total Instruction Executor -/

inductive Avx512Fault where
  | memory (fault : MemoryFault)
  /-- `#GP(0)` alignment fault on `vmovdqa64` when `addr % 64 ≠ 0`. -/
  | unaligned64 (addr : Word)
  | decode (rip : Word)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

structure Avx512State where
  core : Core
  zmms : ZmmRegisters := ZmmRegisters.zero
  rip : Word := 0
  flags : ByteEval.Flags := {}

namespace Avx512State

def readZmm (st : Avx512State) (r : Zmm) : Vec512 := st.zmms.read r

/-- Update `zmm[r] := v` and synchronize `core.xmms` for `zmm0..zmm15`. -/
def setZmm (st : Avx512State) (r : Zmm) (v : Vec512) : Avx512State :=
  let core' := match r.toXmm? with
    | some x => st.core.setXmm x (lo128Of512 v)
    | none => st.core
  { st with core := core', zmms := st.zmms.set r v }

/-- Pure, deterministic architectural semantics of one `Avx512Instr` (does not modify
`rip`, GPRs, or `flags`). -/
def execInstr (i : Avx512Instr) (st : Avx512State) : Except Avx512Fault Avx512State :=
  match i with
  | .vmovdqu64RR dst src => .ok (st.setZmm dst (st.readZmm src))
  | .vmovdqu64Load dst addr => do
      let ea := addr.eval st.core
      let v ← (read512? st.core.memory ea).mapError Avx512Fault.memory
      pure (st.setZmm dst v)
  | .vmovdqu64Store addr src => do
      let ea := addr.eval st.core
      let m' ← (write512? st.core.memory ea (st.readZmm src)).mapError Avx512Fault.memory
      pure { st with core := { st.core with memory := m' } }
  | .vmovdqa64RR dst src => .ok (st.setZmm dst (st.readZmm src))
  | .vmovdqa64Load dst addr => do
      let ea := addr.eval st.core
      if ea.toNat % 64 != 0 then .error (.unaligned64 ea)
      else
        let v ← (read512? st.core.memory ea).mapError Avx512Fault.memory
        pure (st.setZmm dst v)
  | .vmovdqa64Store addr src => do
      let ea := addr.eval st.core
      if ea.toNat % 64 != 0 then .error (.unaligned64 ea)
      else
        let m' ← (write512? st.core.memory ea (st.readZmm src)).mapError Avx512Fault.memory
        pure { st with core := { st.core with memory := m' } }
  | .vpaddq dst s1 s2 => .ok (st.setZmm dst (vec512Add64 (st.readZmm s1) (st.readZmm s2)))
  | .vpsubq dst s1 s2 => .ok (st.setZmm dst (vec512Sub64 (st.readZmm s1) (st.readZmm s2)))
  | .vpaddd dst s1 s2 => .ok (st.setZmm dst (vec512Add32 (st.readZmm s1) (st.readZmm s2)))
  | .vpsubd dst s1 s2 => .ok (st.setZmm dst (vec512Sub32 (st.readZmm s1) (st.readZmm s2)))
  | .vpaddb dst s1 s2 => .ok (st.setZmm dst (vec512Add8  (st.readZmm s1) (st.readZmm s2)))
  | .vpsubb dst s1 s2 => .ok (st.setZmm dst (vec512Sub8  (st.readZmm s1) (st.readZmm s2)))
  | .vpxorq dst s1 s2 => .ok (st.setZmm dst (vec512Xor   (st.readZmm s1) (st.readZmm s2)))
  | .vpandq dst s1 s2 => .ok (st.setZmm dst (vec512And   (st.readZmm s1) (st.readZmm s2)))
  | .vporq  dst s1 s2 => .ok (st.setZmm dst (vec512Or    (st.readZmm s1) (st.readZmm s2)))
  | .vpsllqImm dst src imm => .ok (st.setZmm dst (vec512Shl64 (st.readZmm src) imm))
  | .vpsrlqImm dst src imm => .ok (st.setZmm dst (vec512Shr64 (st.readZmm src) imm))
  | .vprorqImm dst src imm => .ok (st.setZmm dst (vec512Ror64 (st.readZmm src) imm))
  | .vpslldImm dst src imm => .ok (st.setZmm dst (vec512Shl32 (st.readZmm src) imm))
  | .vpsrldImm dst src imm => .ok (st.setZmm dst (vec512Shr32 (st.readZmm src) imm))
  | .vpshufb dst s1 s2 => .ok (st.setZmm dst (vec512ShufB (st.readZmm s1) (st.readZmm s2)))
  | .vpbroadcastqRR dst src => .ok (st.setZmm dst (vec512Broadcast64 (st.readZmm src)))
  | .vpbroadcastqMem dst addr => do
      let ea := addr.eval st.core
      let w ← (read64U? st.core.memory ea).mapError Avx512Fault.memory
      pure (st.setZmm dst (vec512Broadcast64Word w))
  | .vpbroadcastdRR dst src => .ok (st.setZmm dst (vec512Broadcast32 (st.readZmm src)))
  | .vpbroadcastdMem dst addr => do
      let ea := addr.eval st.core
      let w ← (read32U? st.core.memory ea).mapError Avx512Fault.memory
      pure (st.setZmm dst (vec512Broadcast32Word w))
  | .vpbroadcastbRR dst src => .ok (st.setZmm dst (vec512Broadcast8 (st.readZmm src)))
  | .vpbroadcastbMem dst addr => do
      let ea := addr.eval st.core
      let b ← (read8U? st.core.memory ea).mapError Avx512Fault.memory
      pure (st.setZmm dst (vec512Broadcast8Byte b))
  | .vaesenc dst s1 s2 =>
      .ok (st.setZmm dst (vec512AesEnc (st.readZmm s1) (st.readZmm s2)))
  | .vpclmulqdq dst s1 s2 imm =>
      .ok (st.setZmm dst (vec512Pclmulqdq (st.readZmm s1) (st.readZmm s2) imm))
  | .vpmullq dst s1 s2 =>
      .ok (st.setZmm dst (vec512Mul64 (st.readZmm s1) (st.readZmm s2)))
  | .vpermb dst idx src =>
      .ok (st.setZmm dst (vec512PermB (st.readZmm idx) (st.readZmm src)))
  | .vzeroupper =>
      .ok { st with zmms := st.zmms.zeroAllUpper128 }

end Avx512State

end IxCC.X86.Avx2.Avx512
