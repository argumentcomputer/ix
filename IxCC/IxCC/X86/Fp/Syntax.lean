import IxCC.X86.Avx2.Avx512.Syntax

/-!
# Deterministic Hardware IEEE-754 FP/FMA & MXCSR ISA Syntax (`IxCC.X86.Fp.Syntax`)

Defines:
- Architectural MXCSR defaults (`defaultMxcsr = 0x1F80`: IEEE-754 RNE, all 6
  exceptions masked, `FTZ = 0`, `DAZ = 0`) and pure bitfield accessors.
- Pure, `Float`-free, `extern`-free `FpSemantics` interface parameterized by
  explicit `mxcsr : UInt32` (zero rounding nondeterminism, zero implicit FMA
  contraction).
- `FpInstr` AST covering:
  - SSE2 scalar & packed FP (`addss`/`addsd`/`subss`/`subsd`/`mulss`/`mulsd`/
    `divss`/`divsd`/`sqrtss`/`sqrtsd`/`movss`/`movsd`/`movups`/`movupd`)
  - FMA3 (`vfmadd213ss`/`vfmadd213sd`/`vfmadd213ps`/`vfmadd213pd`)
  - AVX2 256-bit FP (`vaddps`/`vaddpd`/`vmulps`/`vmulpd`/`vmovups`)
  - AVX-512 512-bit FP (`vaddps512`/`vaddpd512`/`vmulps512`/`vmulpd512`/
    `vfmadd213ps512`/`vfmadd213pd512`/`vmovups512Load`/`vmovups512Store`)
  - MXCSR control (`ldmxcsr`, `stmxcsr`).
-/

set_option autoImplicit false

namespace IxCC.X86.Fp

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## MXCSR Constants & Rounding Mode Decoding -/

/-- Canonical deterministic MXCSR value: RNE rounding (`RC = 00`), all six
IEEE-754 exception masks set (`PM|UM|OM|ZM|DM|IM = 0x1F80`), `FTZ = 0`, `DAZ = 0`. -/
def defaultMxcsr : UInt32 := 0x1F80

/-- IEEE-754 rounding control (`MXCSR[14:13]`). -/
inductive FpRoundingMode where
  /-- Round to nearest, ties to even (`RC = 00`). -/
  | rne
  /-- Round toward negative infinity (`RC = 01`). -/
  | rdn
  /-- Round toward positive infinity (`RC = 10`). -/
  | rup
  /-- Round toward zero / truncate (`RC = 11`). -/
  | rtz
  deriving DecidableEq, Repr, Inhabited

instance : BEq FpRoundingMode := instBEqOfDecidableEq

/-- Extract rounding mode from `MXCSR[14:13]`. -/
def mxcsrRoundingMode (mxcsr : UInt32) : FpRoundingMode :=
  match (mxcsr.toNat / 8192) % 4 with
  | 0 => .rne
  | 1 => .rdn
  | 2 => .rup
  | _ => .rtz

/-- Extract `FTZ` (Flush-To-Zero, `MXCSR[15]`). -/
def mxcsrFtz (mxcsr : UInt32) : Bool := (mxcsr.toNat / 32768) % 2 == 1

/-- Extract `DAZ` (Denormals-Are-Zero, `MXCSR[6]`). -/
def mxcsrDaz (mxcsr : UInt32) : Bool := (mxcsr.toNat / 64) % 2 == 1

@[simp] theorem defaultMxcsr_rounding : mxcsrRoundingMode defaultMxcsr = .rne := rfl
@[simp] theorem defaultMxcsr_ftz : mxcsrFtz defaultMxcsr = false := rfl
@[simp] theorem defaultMxcsr_daz : mxcsrDaz defaultMxcsr = false := rfl

/-! ## Pure Parameterized IEEE-754 Semantics Interface -/

/-- Pure, deterministic IEEE-754 binary32/binary64 operation table parameterized
explicitly by `mxcsr : UInt32`. Contains no Lean `Float` calls, no `extern`, and
no nondeterministic rounding state. -/
structure FpSemantics where
  add32 : UInt32 → UInt32 → UInt32 → UInt32
  sub32 : UInt32 → UInt32 → UInt32 → UInt32
  mul32 : UInt32 → UInt32 → UInt32 → UInt32
  div32 : UInt32 → UInt32 → UInt32 → UInt32
  sqrt32 : UInt32 → UInt32 → UInt32
  /-- Explicit fused multiply-add: `a * b + c` with a single rounding step. -/
  fma32 : UInt32 → UInt32 → UInt32 → UInt32 → UInt32
  min32 : UInt32 → UInt32 → UInt32 → UInt32
  max32 : UInt32 → UInt32 → UInt32 → UInt32
  add64 : UInt32 → UInt64 → UInt64 → UInt64
  sub64 : UInt32 → UInt64 → UInt64 → UInt64
  mul64 : UInt32 → UInt64 → UInt64 → UInt64
  div64 : UInt32 → UInt64 → UInt64 → UInt64
  sqrt64 : UInt32 → UInt64 → UInt64
  /-- Explicit fused multiply-add: `a * b + c` with a single rounding step. -/
  fma64 : UInt32 → UInt64 → UInt64 → UInt64 → UInt64
  min64 : UInt32 → UInt64 → UInt64 → UInt64
  max64 : UInt32 → UInt64 → UInt64 → UInt64
  cvt32To64 : UInt32 → UInt32 → UInt64
  cvt64To32 : UInt32 → UInt64 → UInt32

/-! ## `FpInstr` Instruction AST -/

/-- SSE2, FMA3, AVX2 FP, AVX-512 FP, and MXCSR control instructions. -/
inductive FpInstr where
  -- SSE2 scalar binary32 / binary64 arithmetic
  | addss (dst src : XMM)
  | addsd (dst src : XMM)
  | subss (dst src : XMM)
  | subsd (dst src : XMM)
  | mulss (dst src : XMM)
  | mulsd (dst src : XMM)
  | divss (dst src : XMM)
  | divsd (dst src : XMM)
  | sqrtss (dst src : XMM)
  | sqrtsd (dst src : XMM)
  -- SSE2 scalar & packed moves
  | movssRR (dst src : XMM)
  | movssLoad (dst : XMM) (addr : MemAddr)
  | movssStore (addr : MemAddr) (src : XMM)
  | movsdRR (dst src : XMM)
  | movsdLoad (dst : XMM) (addr : MemAddr)
  | movsdStore (addr : MemAddr) (src : XMM)
  | movupsRR (dst src : XMM)
  | movupsLoad (dst : XMM) (addr : MemAddr)
  | movupsStore (addr : MemAddr) (src : XMM)
  | movupdRR (dst src : XMM)
  | movupdLoad (dst : XMM) (addr : MemAddr)
  | movupdStore (addr : MemAddr) (src : XMM)
  -- FMA3 (3-byte VEX `0xC4`, map `0F38`, `pp = 66`, `213`: `dst := src1 * dst + src2`)
  | vfmadd213ss (dst src1 src2 : XMM)
  | vfmadd213sd (dst src1 src2 : XMM)
  | vfmadd213ps (dst src1 src2 : Ymm)
  | vfmadd213pd (dst src1 src2 : Ymm)
  -- AVX2 256-bit packed FP (3-byte VEX `0xC4`, map `0F`, `L = 1`)
  | vaddps (dst src1 src2 : Ymm)
  | vaddpd (dst src1 src2 : Ymm)
  | vmulps (dst src1 src2 : Ymm)
  | vmulpd (dst src1 src2 : Ymm)
  | vmovupsRR (dst src : Ymm)
  | vmovupsLoad (dst : Ymm) (addr : MemAddr)
  | vmovupsStore (addr : MemAddr) (src : Ymm)
  -- AVX-512 512-bit packed FP (4-byte EVEX `0x62`, `LL = 2`)
  | vaddps512 (dst src1 src2 : Zmm)
  | vaddpd512 (dst src1 src2 : Zmm)
  | vmulps512 (dst src1 src2 : Zmm)
  | vmulpd512 (dst src1 src2 : Zmm)
  | vfmadd213ps512 (dst src1 src2 : Zmm)
  | vfmadd213pd512 (dst src1 src2 : Zmm)
  | vmovups512Load (dst : Zmm) (addr : MemAddr)
  | vmovups512Store (addr : MemAddr) (src : Zmm)
  -- MXCSR control (`0F AE /2` and `0F AE /3`)
  | ldmxcsr (addr : MemAddr)
  | stmxcsr (addr : MemAddr)
  deriving DecidableEq, Repr, Inhabited

instance : BEq FpInstr := instBEqOfDecidableEq

/-- Whether an `FpInstr` performs hardware floating-point arithmetic or FP control.
(Every constructor in `FpInstr` is hardware FP / MXCSR state.) -/
def FpInstr.isHwFp : FpInstr → Bool
  | _ => true

/-- Whether an `FpInstr` is an explicit fused multiply-add instruction. -/
def FpInstr.isFma : FpInstr → Bool
  | .vfmadd213ss .. | .vfmadd213sd .. | .vfmadd213ps .. | .vfmadd213pd ..
  | .vfmadd213ps512 .. | .vfmadd213pd512 .. => true
  | _ => false

/-- Whether an `FpInstr` reads or writes MXCSR control state. -/
def FpInstr.isMxcsrControl : FpInstr → Bool
  | .ldmxcsr _ | .stmxcsr _ => true
  | _ => false

/-- Memory load operand `(addr, byteWidth)` if this instruction loads from memory. -/
def FpInstr.memLoad? : FpInstr → Option (MemAddr × Nat)
  | .movssLoad _ addr => some (addr, 4)
  | .movsdLoad _ addr => some (addr, 8)
  | .movupsLoad _ addr | .movupdLoad _ addr => some (addr, 16)
  | .vmovupsLoad _ addr => some (addr, 32)
  | .vmovups512Load _ addr => some (addr, 64)
  | .ldmxcsr addr => some (addr, 4)
  | _ => none

/-- Memory store operand `(addr, byteWidth)` if this instruction stores to memory. -/
def FpInstr.memStore? : FpInstr → Option (MemAddr × Nat)
  | .movssStore addr _ => some (addr, 4)
  | .movsdStore addr _ => some (addr, 8)
  | .movupsStore addr _ | .movupdStore addr _ => some (addr, 16)
  | .vmovupsStore addr _ => some (addr, 32)
  | .vmovups512Store addr _ => some (addr, 64)
  | .stmxcsr addr => some (addr, 4)
  | _ => none

/-- Canonical addressing check: all memory operands satisfy `MemAddr.canonical`. -/
def FpInstr.canonical : FpInstr → Bool
  | .movssLoad _ a | .movssStore a _
  | .movsdLoad _ a | .movsdStore a _
  | .movupsLoad _ a | .movupsStore a _
  | .movupdLoad _ a | .movupdStore a _
  | .vmovupsLoad _ a | .vmovupsStore a _
  | .vmovups512Load _ a | .vmovups512Store a _
  | .ldmxcsr a | .stmxcsr a => a.canonical
  | _ => true

/-- Structural normalization ensuring canonical scale bits when `index = none`. -/
def FpInstr.normalize : FpInstr → FpInstr
  | .movssLoad d a => .movssLoad d a.normalize
  | .movssStore a s => .movssStore a.normalize s
  | .movsdLoad d a => .movsdLoad d a.normalize
  | .movsdStore a s => .movsdStore a.normalize s
  | .movupsLoad d a => .movupsLoad d a.normalize
  | .movupsStore a s => .movupsStore a.normalize s
  | .movupdLoad d a => .movupdLoad d a.normalize
  | .movupdStore a s => .movupdStore a.normalize s
  | .vmovupsLoad d a => .vmovupsLoad d a.normalize
  | .vmovupsStore a s => .vmovupsStore a.normalize s
  | .vmovups512Load d a => .vmovups512Load d a.normalize
  | .vmovups512Store a s => .vmovups512Store a.normalize s
  | .ldmxcsr a => .ldmxcsr a.normalize
  | .stmxcsr a => .stmxcsr a.normalize
  | i => i

/-- Return the list of `XMM` registers read by an instruction (for CT taint checking). -/
def FpInstr.readXmms : FpInstr → List XMM
  | .addss d s | .addsd d s | .subss d s | .subsd d s
  | .mulss d s | .mulsd d s | .divss d s | .divsd d s => [d, s]
  | .sqrtss d s | .sqrtsd d s => [d, s]
  | .movssRR d s | .movsdRR d s => [d, s]
  | .movupsRR _ s | .movupdRR _ s => [s]
  | .movssStore _ s | .movsdStore _ s | .movupsStore _ s | .movupdStore _ s => [s]
  | .vfmadd213ss d s1 s2 | .vfmadd213sd d s1 s2 => [d, s1, s2]
  | _ => []

/-- Return the list of `Ymm` registers read by an instruction. -/
def FpInstr.readYmms : FpInstr → List Ymm
  | .vfmadd213ps d s1 s2 | .vfmadd213pd d s1 s2 => [d, s1, s2]
  | .vaddps _ s1 s2 | .vaddpd _ s1 s2
  | .vmulps _ s1 s2 | .vmulpd _ s1 s2 => [s1, s2]
  | .vmovupsRR _ s | .vmovupsStore _ s => [s]
  | _ => []

/-- Return the list of `Zmm` registers read by an instruction. -/
def FpInstr.readZmms : FpInstr → List Zmm
  | .vfmadd213ps512 d s1 s2 | .vfmadd213pd512 d s1 s2 => [d, s1, s2]
  | .vaddps512 _ s1 s2 | .vaddpd512 _ s1 s2
  | .vmulps512 _ s1 s2 | .vmulpd512 _ s1 s2 => [s1, s2]
  | .vmovups512Store _ s => [s]
  | _ => []

end IxCC.X86.Fp
