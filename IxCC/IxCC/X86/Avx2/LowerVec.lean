import IxCC.X86.Avx2.Proof
import IxCC.X86.Avx2.Avx512.Proof

/-!
# Target-Neutral Vector Op Lowering to AVX2 (`ymm`) & AVX-512 (`zmm`) (`IxCC.X86.Avx2.LowerVec`)

Defines:
1. Target-neutral `VecWidth` (`v128`, `v256`, `v512`), `LaneWidth` (`w8`, `w16`, `w32`, `w64`),
   and `VecOp` covering `add`, `sub`, `xor`, `and`, `or`, `shl`, `shr`, `ror`, `shuffle`,
   `broadcast`, `load`, and `store` over 8/16/32/64-bit lanes (matching `BLAKE2b-512` 64-bit
   ARX and `BlackQuartz` SHAKE/BLAKE2b byte/word ops).
2. Exact pure semantics `evalVec128`, `evalVec256`, and `evalVec512`.
3. Verified lowering:
   - `lowerVec256` / `lowerVec128` to `Avx2Instr` (with `vzeroupper` exit hygiene in
     `lowerVec256Kernel`, matching Mode `0x04` `.modern`), including exact `sub64`, `sub16`,
     `ror64`, `ror32`, and `broadcast64` lowering sequences.
   - `lowerVec512` to `Avx512Instr` (with `vzeroupper` exit hygiene in `lowerVec512Kernel`,
     matching Mode `0x04` `.avx512`), lowering 64-bit lane rotate `ror .w64` to a **single**
     `vprorqImm` instruction.
4. Full simulation soundness theorems (`lowerVec256_sound`, `lowerVec128_sound`,
   `lowerVec512_sound`), `BLAKE2b-512` / `BlackQuartz` coverage theorems, and canonical
   encoding compatibility (`lowerVec256_canonical`, `lowerVec512_canonical`).
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.LowerVec

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## Target-Neutral Vector Descriptor -/

/-- Target-neutral vector register width. -/
inductive VecWidth where
  | v128
  | v256
  | v512
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Byte width of a vector value. -/
def VecWidth.bytes : VecWidth → Nat
  | .v128 => 16
  | .v256 => 32
  | .v512 => 64

/-- Target-neutral integer lane width. -/
inductive LaneWidth where
  | w8
  | w16
  | w32
  | w64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Target-neutral vector operation descriptor matching `BLAKE2b-512` 64-bit ARX and
`BlackQuartz` SHAKE/BLAKE2b byte/word kernels. -/
inductive VecOp where
  | add (lw : LaneWidth)
  | sub (lw : LaneWidth)
  | xor
  | and
  | or
  | shl (lw : LaneWidth) (imm : UInt8)
  | shr (lw : LaneWidth) (imm : UInt8)
  | ror (lw : LaneWidth) (imm : UInt8)
  /-- In-lane 16-byte lookup shuffle (`vpshufb`). -/
  | shuffle
  /-- Broadcast lane `0` of `lw` across all lanes. -/
  | broadcast (lw : LaneWidth)
  /-- 128-bit lane AES encryption round (`aesenc` / `vaesenc`; `s1` = state, `s2` = round key). -/
  | aesenc
  /-- 128-bit lane carry-less multiply (`pclmulqdq` / `vpclmulqdq`). -/
  | pclmulqdq (imm : UInt8)
  /-- Packed 64-bit wrapping low integer multiply (`vpmullq` on AVX-512). -/
  | mull64
  /-- Full 64-byte cross-lane byte permute (`vpermb` on AVX-512; `s1` = index, `s2` = source). -/
  | permb
  | load
  | store
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## 128-bit Lane Views & Pure Semantics (`evalVec128`) -/

def lane64_128 (v : Vec128) (i : Fin 2) : UInt64 :=
  UInt64.ofBitVec (v.extractLsb' (64 * i.val) 64)

def ofLanes64_128 (f : Fin 2 → UInt64) : Vec128 :=
  concatLanes 64 2 (fun i => (f i).toBitVec)

def lane32_128 (v : Vec128) (i : Fin 4) : UInt32 :=
  UInt32.ofBitVec (v.extractLsb' (32 * i.val) 32)

def ofLanes32_128 (f : Fin 4 → UInt32) : Vec128 :=
  concatLanes 32 4 (fun i => (f i).toBitVec)

def lane16_128 (v : Vec128) (i : Fin 8) : UInt16 :=
  UInt16.ofBitVec (v.extractLsb' (16 * i.val) 16)

def ofLanes16_128 (f : Fin 8 → UInt16) : Vec128 :=
  concatLanes 16 8 (fun i => (f i).toBitVec)

def lane8_128 (v : Vec128) (i : Fin 16) : UInt8 :=
  UInt8.ofBitVec (v.extractLsb' (8 * i.val) 8)

def ofLanes8_128 (f : Fin 16 → UInt8) : Vec128 :=
  concatLanes 8 16 (fun i => (f i).toBitVec)

def shl8Lane (x : UInt8) (imm : UInt8) : UInt8 :=
  if imm.toNat < 8 then x <<< imm else 0

def shr8Lane (x : UInt8) (imm : UInt8) : UInt8 :=
  if imm.toNat < 8 then x >>> imm else 0

def ror8Lane (x : UInt8) (imm : UInt8) : UInt8 :=
  let s := imm.toNat % 8
  if s == 0 then x else (x >>> UInt8.ofNat s) ||| (x <<< UInt8.ofNat (8 - s))

def shl16Lane (x : UInt16) (imm : UInt8) : UInt16 :=
  if imm.toNat < 16 then x <<< imm.toUInt16 else 0

def shr16Lane (x : UInt16) (imm : UInt8) : UInt16 :=
  if imm.toNat < 16 then x >>> imm.toUInt16 else 0

def ror16Lane (x : UInt16) (imm : UInt8) : UInt16 :=
  let s := imm.toNat % 16
  if s == 0 then x else (x >>> UInt16.ofNat s) ||| (x <<< UInt16.ofNat (16 - s))

/-- Pure 128-bit vector operation semantics (returns `none` for memory ops `load`/`store`). -/
def evalVec128 (op : VecOp) (a b : Vec128) : Option Vec128 :=
  match op with
  | .add .w8  => some (ofLanes8_128  fun i => lane8_128 a i + lane8_128 b i)
  | .add .w16 => some (ofLanes16_128 fun i => lane16_128 a i + lane16_128 b i)
  | .add .w32 => some (ofLanes32_128 fun i => lane32_128 a i + lane32_128 b i)
  | .add .w64 => some (ofLanes64_128 fun i => lane64_128 a i + lane64_128 b i)
  | .sub .w8  => some (ofLanes8_128  fun i => lane8_128 a i - lane8_128 b i)
  | .sub .w16 => some (ofLanes16_128 fun i => lane16_128 a i - lane16_128 b i)
  | .sub .w32 => some (ofLanes32_128 fun i => lane32_128 a i - lane32_128 b i)
  | .sub .w64 => some (ofLanes64_128 fun i => lane64_128 a i - lane64_128 b i)
  | .xor => some (a ^^^ b)
  | .and => some (a &&& b)
  | .or  => some (a ||| b)
  | .shl .w8  imm => some (ofLanes8_128  fun i => shl8Lane  (lane8_128 a i) imm)
  | .shl .w16 imm => some (ofLanes16_128 fun i => shl16Lane (lane16_128 a i) imm)
  | .shl .w32 imm => some (ofLanes32_128 fun i => shl32Lane (lane32_128 a i) imm)
  | .shl .w64 imm => some (ofLanes64_128 fun i => shl64Lane (lane64_128 a i) imm)
  | .shr .w8  imm => some (ofLanes8_128  fun i => shr8Lane  (lane8_128 a i) imm)
  | .shr .w16 imm => some (ofLanes16_128 fun i => shr16Lane (lane16_128 a i) imm)
  | .shr .w32 imm => some (ofLanes32_128 fun i => shr32Lane (lane32_128 a i) imm)
  | .shr .w64 imm => some (ofLanes64_128 fun i => shr64Lane (lane64_128 a i) imm)
  | .ror .w8  imm => some (ofLanes8_128  fun i => ror8Lane  (lane8_128 a i) imm)
  | .ror .w16 imm => some (ofLanes16_128 fun i => ror16Lane (lane16_128 a i) imm)
  | .ror .w32 imm => some (ofLanes32_128 fun i => ror32Lane (lane32_128 a i) imm)
  | .ror .w64 imm => some (ofLanes64_128 fun i => ror64Lane (lane64_128 a i) imm)
  | .shuffle => some (ofLanes8_128 fun i =>
      let c := lane8_128 b i
      if c.toNat ≥ 128 then 0
      else lane8_128 a ⟨c.toNat % 16, Nat.mod_lt _ (by decide)⟩)
  | .broadcast .w8  => some (ofLanes8_128  fun _ => lane8_128 a 0)
  | .broadcast .w16 => some (ofLanes16_128 fun _ => lane16_128 a 0)
  | .broadcast .w32 => some (ofLanes32_128 fun _ => lane32_128 a 0)
  | .broadcast .w64 => some (ofLanes64_128 fun _ => lane64_128 a 0)
  | .aesenc => some (Table.aesEnc a b)
  | .pclmulqdq imm => some (Table.pclmulqdqOp a b imm.toUInt64)
  | .mull64 => some (ofLanes64_128 fun i => lane64_128 a i * lane64_128 b i)
  | .permb => none
  | .load | .store => none

/-! ## Pure 256-bit Semantics (`evalVec256`) -/

def vec256Sub16 (a b : Vec256) : Vec256 := ofLanes16 fun i => lane16 a i - lane16 b i
def vec256Sub64 (a b : Vec256) : Vec256 := ofLanes64 fun i => lane64 a i - lane64 b i
def vec256Ror32 (a : Vec256) (imm : UInt8) : Vec256 := ofLanes32 fun i => ror32Lane (lane32 a i) imm
def vec256Ror64 (a : Vec256) (imm : UInt8) : Vec256 := ofLanes64 fun i => ror64Lane (lane64 a i) imm
def vec256Broadcast64 (a : Vec256) : Vec256 := ofLanes64 fun _ => lane64 a 0
def vec256Broadcast16 (a : Vec256) : Vec256 := ofLanes16 fun _ => lane16 a 0

/-- Pure 256-bit vector operation semantics (returns `none` for memory ops `load`/`store`). -/
def evalVec256 (op : VecOp) (a b : Vec256) : Option Vec256 :=
  match op with
  | .add .w8  => some (vec256Add8 a b)
  | .add .w16 => some (vec256Add16 a b)
  | .add .w32 => some (vec256Add32 a b)
  | .add .w64 => some (vec256Add64 a b)
  | .sub .w8  => some (vec256Sub8 a b)
  | .sub .w16 => some (vec256Sub16 a b)
  | .sub .w32 => some (vec256Sub32 a b)
  | .sub .w64 => some (vec256Sub64 a b)
  | .xor => some (vec256Xor a b)
  | .and => some (vec256And a b)
  | .or  => some (vec256Or a b)
  | .shl .w8  imm => some (ofLanes8  fun i => shl8Lane  (lane8 a i) imm)
  | .shl .w16 imm => some (ofLanes16 fun i => shl16Lane (lane16 a i) imm)
  | .shl .w32 imm => some (vec256Shl32 a imm)
  | .shl .w64 imm => some (vec256Shl64 a imm)
  | .shr .w8  imm => some (ofLanes8  fun i => shr8Lane  (lane8 a i) imm)
  | .shr .w16 imm => some (ofLanes16 fun i => shr16Lane (lane16 a i) imm)
  | .shr .w32 imm => some (vec256Shr32 a imm)
  | .shr .w64 imm => some (vec256Shr64 a imm)
  | .ror .w8  imm => some (ofLanes8  fun i => ror8Lane  (lane8 a i) imm)
  | .ror .w16 imm => some (ofLanes16 fun i => ror16Lane (lane16 a i) imm)
  | .ror .w32 imm => some (vec256Ror32 a imm)
  | .ror .w64 imm => some (vec256Ror64 a imm)
  | .shuffle => some (vec256ShufB a b)
  | .broadcast .w8  => some (vec256Broadcast8 a)
  | .broadcast .w16 => some (vec256Broadcast16 a)
  | .broadcast .w32 => some (vec256Broadcast32 a)
  | .broadcast .w64 => some (vec256Broadcast64 a)
  | .aesenc => some (ofHalves128
      (Table.aesEnc (lo128 a) (lo128 b))
      (Table.aesEnc (hi128 a) (hi128 b)))
  | .pclmulqdq imm => some (ofHalves128
      (Table.pclmulqdqOp (lo128 a) (lo128 b) imm.toUInt64)
      (Table.pclmulqdqOp (hi128 a) (hi128 b) imm.toUInt64))
  | .mull64 => some (ofLanes64 fun i => lane64 a i * lane64 b i)
  | .permb => none
  | .load | .store => none

/-! ## Pure 512-bit Semantics (`evalVec512`) -/

def vec512Add16 (a b : Vec512) : Vec512 := ofLanes16_512 fun i => lane16_512 a i + lane16_512 b i
def vec512Sub16 (a b : Vec512) : Vec512 := ofLanes16_512 fun i => lane16_512 a i - lane16_512 b i
def vec512Ror32 (a : Vec512) (imm : UInt8) : Vec512 := ofLanes32_512 fun i => ror32Lane (lane32_512 a i) imm
def vec512Broadcast16 (a : Vec512) : Vec512 := ofLanes16_512 fun _ => lane16_512 a 0

/-- Pure 512-bit vector operation semantics (returns `none` for memory ops `load`/`store`). -/
def evalVec512 (op : VecOp) (a b : Vec512) : Option Vec512 :=
  match op with
  | .add .w8  => some (vec512Add8 a b)
  | .add .w16 => some (vec512Add16 a b)
  | .add .w32 => some (vec512Add32 a b)
  | .add .w64 => some (vec512Add64 a b)
  | .sub .w8  => some (vec512Sub8 a b)
  | .sub .w16 => some (vec512Sub16 a b)
  | .sub .w32 => some (vec512Sub32 a b)
  | .sub .w64 => some (vec512Sub64 a b)
  | .xor => some (vec512Xor a b)
  | .and => some (vec512And a b)
  | .or  => some (vec512Or a b)
  | .shl .w8  imm => some (ofLanes8_512  fun i => shl8Lane  (lane8_512 a i) imm)
  | .shl .w16 imm => some (ofLanes16_512 fun i => shl16Lane (lane16_512 a i) imm)
  | .shl .w32 imm => some (vec512Shl32 a imm)
  | .shl .w64 imm => some (vec512Shl64 a imm)
  | .shr .w8  imm => some (ofLanes8_512  fun i => shr8Lane  (lane8_512 a i) imm)
  | .shr .w16 imm => some (ofLanes16_512 fun i => shr16Lane (lane16_512 a i) imm)
  | .shr .w32 imm => some (vec512Shr32 a imm)
  | .shr .w64 imm => some (vec512Shr64 a imm)
  | .ror .w8  imm => some (ofLanes8_512  fun i => ror8Lane  (lane8_512 a i) imm)
  | .ror .w16 imm => some (ofLanes16_512 fun i => ror16Lane (lane16_512 a i) imm)
  | .ror .w32 imm => some (vec512Ror32 a imm)
  | .ror .w64 imm => some (vec512Ror64 a imm)
  | .shuffle => some (vec512ShufB a b)
  | .broadcast .w8  => some (vec512Broadcast8 a)
  | .broadcast .w16 => some (vec512Broadcast16 a)
  | .broadcast .w32 => some (vec512Broadcast32 a)
  | .broadcast .w64 => some (vec512Broadcast64 a)
  | .aesenc => some (vec512AesEnc a b)
  | .pclmulqdq imm => some (vec512Pclmulqdq a b imm)
  | .mull64 => some (vec512Mul64 a b)
  | .permb => some (vec512PermB a b)
  | .load | .store => none

/-! ## Multi-Instruction Execution Helpers -/

def execAvx2Seq : List Avx2Instr → Avx2State → Except Avx2Fault Avx2State
  | [], st => .ok st
  | i :: rest, st => do
      let st' ← Avx2State.execInstr i st
      execAvx2Seq rest st'

def execAvx512Seq : List Avx512Instr → Avx512State → Except Avx512Fault Avx512State
  | [], st => .ok st
  | i :: rest, st => do
      let st' ← Avx512State.execInstr i st
      execAvx512Seq rest st'

/-! ## Lowering to AVX2 (`ymm`, Mode `0x04` `.modern`) -/

/-- Three scratch `Ymm` registers used for synthesized multi-instruction ops
(`sub64`, `sub16`, `ror64`, `ror32`, `broadcast64`). -/
structure Avx2Scratch where
  t1 : Ymm
  t2 : Ymm
  t3 : Ymm
  deriving BEq, DecidableEq, Repr

/-- Disjointness contract for `Avx2Scratch` relative to inputs `s1` and `s2`. -/
def Avx2Scratch.ok (sc : Avx2Scratch) (s1 s2 : Ymm) : Prop :=
  sc.t1 ≠ sc.t2 ∧ sc.t1 ≠ sc.t3 ∧ sc.t2 ≠ sc.t3 ∧
  sc.t1 ≠ s1 ∧ sc.t1 ≠ s2 ∧
  sc.t2 ≠ s1 ∧ sc.t2 ≠ s2 ∧
  sc.t3 ≠ s1 ∧ sc.t3 ≠ s2

/-- Lower a target-neutral `VecOp` to a canonical `Avx2Instr` sequence (used for both
`v256` and `v128` via lower-128 lane projection). -/
def lowerVec256 (sc : Avx2Scratch) (op : VecOp) (dst s1 s2 : Ymm)
    (addr? : Option MemAddr := none) : Option (List Avx2Instr) :=
  match op with
  | .add .w8  => some [.vpaddb dst s1 s2]
  | .add .w16 => some [.vpaddw dst s1 s2]
  | .add .w32 => some [.vpaddd dst s1 s2]
  | .add .w64 => some [.vpaddq dst s1 s2]
  | .sub .w8  => some [.vpsubb dst s1 s2]
  | .sub .w16 =>
      -- Synthesize exact 16×16-bit wrapping sub: a + (~b) + ((-1)*(-1))
      some [ .vpcmpeqb sc.t1 s1 s1,
             .vpmullw  sc.t2 sc.t1 sc.t1,
             .vpxor    sc.t3 s2 sc.t1,
             .vpaddw   sc.t1 s1 sc.t3,
             .vpaddw   dst   sc.t1 sc.t2 ]
  | .sub .w32 => some [.vpsubd dst s1 s2]
  | .sub .w64 =>
      -- Synthesize exact 4×64-bit wrapping sub: a + (~b) + (allOnes >>> 63)
      some [ .vpcmpeqb  sc.t1 s1 s1,
             .vpsrlqImm sc.t2 sc.t1 63,
             .vpxor     sc.t3 s2 sc.t1,
             .vpaddq    sc.t1 s1 sc.t3,
             .vpaddq    dst   sc.t1 sc.t2 ]
  | .xor => some [.vpxor dst s1 s2]
  | .and => some [.vpand dst s1 s2]
  | .or  => some [.vpor dst s1 s2]
  | .shl .w32 imm => some [.vpslldImm dst s1 imm]
  | .shl .w64 imm => some [.vpsllqImm dst s1 imm]
  | .shr .w32 imm => some [.vpsrldImm dst s1 imm]
  | .shr .w64 imm => some [.vpsrlqImm dst s1 imm]
  | .ror .w32 imm =>
      let s := imm.toNat % 32
      if s == 0 then some [.vmovdquRR dst s1]
      else some [ .vpsrldImm sc.t1 s1 (UInt8.ofNat s),
                  .vpslldImm sc.t2 s1 (UInt8.ofNat (32 - s)),
                  .vpor      dst   sc.t1 sc.t2 ]
  | .ror .w64 imm =>
      let s := imm.toNat % 64
      if s == 0 then some [.vmovdquRR dst s1]
      else some [ .vpsrlqImm sc.t1 s1 (UInt8.ofNat s),
                  .vpsllqImm sc.t2 s1 (UInt8.ofNat (64 - s)),
                  .vpor      dst   sc.t1 sc.t2 ]
  | .shuffle => some [.vpshufb dst s1 s2]
  | .broadcast .w8  => some [.vpbroadcastbRR dst s1]
  | .broadcast .w32 => some [.vpbroadcastdRR dst s1]
  | .broadcast .w64 =>
      some [ .vpshufd sc.t1 s1 0x44,
             .vperm2i128 dst sc.t1 sc.t1 0x00 ]
  | .load => addr?.map fun a => [.vmovdquLoad dst a]
  | .store => addr?.map fun a => [.vmovdquStore a s1]
  | _ => none

/-- Lower a `v128` vector operation to `Avx2Instr` (operating in the lower 128-bit lane). -/
abbrev lowerVec128 (sc : Avx2Scratch) (op : VecOp) (dst s1 s2 : Ymm)
    (addr? : Option MemAddr := none) : Option (List Avx2Instr) :=
  lowerVec256 sc op dst s1 s2 addr?

/-- Append `vzeroupper` exit hygiene on 256-bit AVX2 micro-kernels (Mode `0x04` `.modern`). -/
def lowerVec256Kernel (body : List Avx2Instr) : List Avx2Instr :=
  withZeroUpperExit body

/-! ## Lowering to AVX-512 (`zmm`, Mode `0x04` `.avx512`) -/

/-- Two scratch `Zmm` registers used for synthesized 32-bit lane rotates (`ror .w32`). -/
structure Avx512Scratch where
  t1 : Zmm
  t2 : Zmm
  deriving BEq, DecidableEq, Repr

def Avx512Scratch.ok (sc : Avx512Scratch) (s1 : Zmm) : Prop :=
  sc.t1 ≠ sc.t2 ∧ sc.t1 ≠ s1 ∧ sc.t2 ≠ s1

/-- Lower 128-bit crypto `VecOp`s (`aesenc`, `pclmulqdq`) to their exact baseline x86-64
SSE/AES-NI/PCLMULQDQ table rows (`IxCC.X86.Op`). -/
def lowerVec128Crypto? : VecOp → Option Op
  | .aesenc => some { mn := .aesenc, w := .w64, form := .RM }
  | .pclmulqdq _ => some Op.pclmulqdqRRI8
  | _ => none

/-- Lower a target-neutral `VecOp` to a canonical `Avx512Instr` sequence.
Note `ror .w64` (used by `BLAKE2b-512` rotations 32, 24, 16, 63) lowers to a **single**
`vprorqImm` instruction, and `aesenc`, `pclmulqdq`, `mull64`, `permb` each lower to a
single 512-bit EVEX instruction. -/
def lowerVec512 (sc : Avx512Scratch) (op : VecOp) (dst s1 s2 : Zmm)
    (addr? : Option MemAddr := none) : Option (List Avx512Instr) :=
  match op with
  | .add .w8  => some [.vpaddb dst s1 s2]
  | .add .w32 => some [.vpaddd dst s1 s2]
  | .add .w64 => some [.vpaddq dst s1 s2]
  | .sub .w8  => some [.vpsubb dst s1 s2]
  | .sub .w32 => some [.vpsubd dst s1 s2]
  | .sub .w64 => some [.vpsubq dst s1 s2]
  | .xor => some [.vpxorq dst s1 s2]
  | .and => some [.vpandq dst s1 s2]
  | .or  => some [.vporq dst s1 s2]
  | .shl .w32 imm => some [.vpslldImm dst s1 imm]
  | .shl .w64 imm => some [.vpsllqImm dst s1 imm]
  | .shr .w32 imm => some [.vpsrldImm dst s1 imm]
  | .shr .w64 imm => some [.vpsrlqImm dst s1 imm]
  | .ror .w32 imm =>
      let s := imm.toNat % 32
      if s == 0 then some [.vmovdqu64RR dst s1]
      else some [ .vpsrldImm sc.t1 s1 (UInt8.ofNat s),
                  .vpslldImm sc.t2 s1 (UInt8.ofNat (32 - s)),
                  .vporq     dst   sc.t1 sc.t2 ]
  | .ror .w64 imm => some [.vprorqImm dst s1 imm]
  | .shuffle => some [.vpshufb dst s1 s2]
  | .broadcast .w8  => some [.vpbroadcastbRR dst s1]
  | .broadcast .w32 => some [.vpbroadcastdRR dst s1]
  | .broadcast .w64 => some [.vpbroadcastqRR dst s1]
  | .aesenc => some [.vaesenc dst s1 s2]
  | .pclmulqdq imm => some [.vpclmulqdq dst s1 s2 imm]
  | .mull64 => some [.vpmullq dst s1 s2]
  | .permb => some [.vpermb dst s1 s2]
  | .load => addr?.map fun a => [.vmovdqu64Load dst a]
  | .store => addr?.map fun a => [.vmovdqu64Store a s1]
  | _ => none

/-- Append `vzeroupper` exit hygiene on 512-bit AVX-512 micro-kernels (Mode `0x04` `.avx512`). -/
def lowerVec512Kernel (body : List Avx512Instr) : List Avx512Instr :=
  body ++ [.vzeroupper]

/-! ## Helper Algebraic Lemmas for Synthesized AVX2 & AVX-512 Ops -/

private theorem bitvec_allOnes8 (i : Fin 8) : (0xFF#8).getLsbD i.val = true := by
  have h : (0xFF#8 : BitVec 8) = BitVec.allOnes 8 := rfl
  rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true i.isLt
private theorem bitvec_allOnes16 (i : Fin 16) : (0xFFFF#16).getLsbD i.val = true := by
  have h : (0xFFFF#16 : BitVec 16) = BitVec.allOnes 16 := rfl
  rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true i.isLt
private theorem bitvec_allOnes64 (i : Fin 64) : (0xFFFFFFFFFFFFFFFF#64).getLsbD i.val = true := by
  have h : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true i.isLt

private theorem lane8_cmpEq8_self (v : Vec256) (k : Fin 32) :
    lane8 (vec256CmpEq8 v v) k = 0xFF := by
  simp [vec256CmpEq8, lane8_ofLanes8]

private theorem extract_allOnes_byte (v : Vec256) (j : Nat) (hj : j < 256) :
    (vec256CmpEq8 v v).getLsbD j = true := by
  have hbyte : j / 8 < 32 := by omega
  have hbit : j % 8 < 8 := Nat.mod_lt _ (by omega)
  have hlane := lane8_cmpEq8_self v ⟨j / 8, hbyte⟩
  have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (j % 8)) hlane
  have heq : 8 * (j / 8) + j % 8 = j := by omega
  have hff : (0xFF : UInt8).toBitVec.getLsbD (j % 8) = true := bitvec_allOnes8 ⟨j % 8, hbit⟩
  rw [hff] at hb
  simpa [lane8, BitVec.getLsbD_extractLsb', hbit, heq] using hb

private theorem lane64_cmpEq8_self (v : Vec256) (k : Fin 4) :
    lane64 (vec256CmpEq8 v v) k = 0xFFFFFFFFFFFFFFFF := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hlt : 64 * k.val + b < 256 := by have := k.isLt; omega
  have h1 : (vec256CmpEq8 v v).getLsbD (64 * k.val + b) = true := extract_allOnes_byte v _ hlt
  have h2 : (0xFFFFFFFFFFFFFFFF#64).getLsbD b = true := bitvec_allOnes64 ⟨b, hb⟩
  simp only [lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hb, decide_true,
    Bool.true_and, h1]
  exact h2.symm

private theorem lane16_cmpEq8_self (v : Vec256) (k : Fin 16) :
    lane16 (vec256CmpEq8 v v) k = 0xFFFF := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hlt : 16 * k.val + b < 256 := by have := k.isLt; omega
  have h1 : (vec256CmpEq8 v v).getLsbD (16 * k.val + b) = true := extract_allOnes_byte v _ hlt
  have h2 : (0xFFFF#16).getLsbD b = true := bitvec_allOnes16 ⟨b, hb⟩
  simp only [lane16, UInt16.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hb, decide_true,
    Bool.true_and, h1]
  exact h2.symm

private theorem vec256_eq_of_lane64 {a b : Vec256} (h : ∀ k : Fin 4, lane64 a k = lane64 b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 64 < 4 := by omega
  have hb : j % 64 < 64 := Nat.mod_lt _ (by omega)
  have hl := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (j % 64)) (h ⟨j / 64, hk⟩)
  have heq : 64 * (j / 64) + j % 64 = j := by omega
  simpa [lane64, BitVec.getLsbD_extractLsb', hb, heq] using hl

private theorem vec256_eq_of_lane32 {a b : Vec256} (h : ∀ k : Fin 8, lane32 a k = lane32 b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 32 < 8 := by omega
  have hb : j % 32 < 32 := Nat.mod_lt _ (by omega)
  have hl := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (j % 32)) (h ⟨j / 32, hk⟩)
  have heq : 32 * (j / 32) + j % 32 = j := by omega
  simpa [lane32, BitVec.getLsbD_extractLsb', hb, heq] using hl

private theorem vec256_eq_of_lane16 {a b : Vec256} (h : ∀ k : Fin 16, lane16 a k = lane16 b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 16 < 16 := by omega
  have hb : j % 16 < 16 := Nat.mod_lt _ (by omega)
  have hl := congrArg (fun x : UInt16 => x.toBitVec.getLsbD (j % 16)) (h ⟨j / 16, hk⟩)
  have heq : 16 * (j / 16) + j % 16 = j := by omega
  simpa [lane16, BitVec.getLsbD_extractLsb', hb, heq] using hl

private theorem lane64_vpor_256 (a b : Vec256) (k : Fin 4) :
    lane64 (vec256Or a b) k = lane64 a k ||| lane64 b k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [lane64, vec256Or, hi]

private theorem uint64_sub_via_not_add (a b : UInt64) :
    (a + (b ^^^ 0xFFFFFFFFFFFFFFFF)) + 1 = a - b := by
  apply UInt64.toBitVec_inj.mp
  have hnot : b.toBitVec ^^^ (0xFFFFFFFFFFFFFFFF#64) = ~~~b.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (0xFFFFFFFFFFFFFFFF#64).getLsbD i = true := bitvec_allOnes64 ⟨i, hi⟩
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, h1]
    simp [hi]
  show (a.toBitVec + (b.toBitVec ^^^ 0xFFFFFFFFFFFFFFFF#64)) + 1#64 = a.toBitVec - b.toBitVec
  rw [hnot, BitVec.add_assoc, show ~~~b.toBitVec + 1#64 = -b.toBitVec from (BitVec.neg_eq_not_add b.toBitVec).symm]
  exact (BitVec.sub_eq_add_neg a.toBitVec b.toBitVec).symm

private theorem uint16_sub_via_not_add (a b : UInt16) :
    (a + (b ^^^ 0xFFFF)) + 1 = a - b := by
  apply UInt16.toBitVec_inj.mp
  have hnot : b.toBitVec ^^^ (0xFFFF#16) = ~~~b.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (0xFFFF#16).getLsbD i = true := bitvec_allOnes16 ⟨i, hi⟩
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, h1]
    simp [hi]
  show (a.toBitVec + (b.toBitVec ^^^ 0xFFFF#16)) + 1#16 = a.toBitVec - b.toBitVec
  rw [hnot, BitVec.add_assoc, show ~~~b.toBitVec + 1#16 = -b.toBitVec from (BitVec.neg_eq_not_add b.toBitVec).symm]
  exact (BitVec.sub_eq_add_neg a.toBitVec b.toBitVec).symm

private theorem broadcast64_via_shuf_perm (a : Vec256) :
    vec256Perm2i128 (vec256Shuf32 a 0x44) (vec256Shuf32 a 0x44) 0x00 = vec256Broadcast64 a := by
  have hshuf : ∀ (j : Nat), j < 128 → (vec256Shuf32 a 0x44).getLsbD j = a.getLsbD (j % 64) := by
    intro j hj
    have hrem : j % 32 < 32 := Nat.mod_lt _ (by omega)
    have hslot : j / 32 < 4 := by omega
    have h32 := lane32_vpshufd a 0x44 ⟨j / 32, by omega⟩
    have hbit := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (j % 32)) h32
    have h1 : 32 * (j / 32) + j % 32 = j := by omega
    have hsel : shuf32Sel 0x44 ((j / 32) % 4) = (j / 32) % 2 := by
      have hdiv := hslot
      cases hq : j / 32 with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ m => cases m with
          | zero => rfl
          | succ p => cases p with
            | zero => rfl
            | succ _ => omega
    have h2 : 32 * ((j / 32) % 2) + j % 32 = j % 64 := by omega
    have hhb : (if j / 32 < 4 then 0 else 4) = 0 := ite_eq_left hslot
    simpa only [lane32, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hrem, decide_true,
      Bool.true_and, hhb, Nat.zero_add, hsel, h1, h2] using hbit
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hperm : (vec256Perm2i128 (vec256Shuf32 a 0x44) (vec256Shuf32 a 0x44) 0x00).getLsbD j =
      (lo128 (vec256Shuf32 a 0x44)).getLsbD (j % 128) := by
    have hlo : lo128 (vec256Perm2i128 (vec256Shuf32 a 0x44) (vec256Shuf32 a 0x44) 0x00) =
        lo128 (vec256Shuf32 a 0x44) := lo128_ofHalves128 _ _
    have hhi : hi128 (vec256Perm2i128 (vec256Shuf32 a 0x44) (vec256Shuf32 a 0x44) 0x00) =
        lo128 (vec256Shuf32 a 0x44) := hi128_ofHalves128 _ _
    rw [← ofHalves128_lo_hi (vec256Perm2i128 (vec256Shuf32 a 0x44) (vec256Shuf32 a 0x44) 0x00), hlo, hhi]
    rw [ofHalves128, BitVec.getLsbD_append]
    by_cases hlt : j < 128
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp [hlt, show j - 128 = j % 128 by omega]
  rw [hperm]
  have hm128 : j % 128 < 128 := Nat.mod_lt _ (by omega)
  have hm64 : j % 128 % 64 = j % 64 := by omega
  have hdst : (vec256Broadcast64 a).getLsbD j = a.getLsbD (j % 64) := by
    have hl := lane64_ofLanes64 (fun _ : Fin 4 => lane64 a 0) ⟨j / 64, by omega⟩
    have hb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (j % 64)) hl
    have hrem : j % 64 < 64 := Nat.mod_lt _ (by omega)
    have hidx : 64 * (j / 64) + j % 64 = j := by omega
    simpa only [vec256Broadcast64, lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb',
      hrem, decide_true, Bool.true_and, show (0 : Fin 4).val = 0 from rfl, Nat.mul_zero, Nat.zero_add, hidx] using hb
  rw [hdst, lo128, BitVec.getLsbD_extractLsb']
  simp only [hm128, decide_true, Bool.true_and, Nat.zero_add, hshuf (j % 128) hm128, hm64]

/-! ## Soundness Theorems: `lowerVec256_sound`, `lowerVec128_sound`, `lowerVec512_sound` -/

private theorem avx2_readYmm_setYmm_eq (st : Avx2State) (r : Ymm) (v : Vec256) :
    (st.setYmm r v).readYmm r = v := by
  simp [Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_eq]

private theorem avx2_readYmm_setYmm_ne (st : Avx2State) {r1 r2 : Ymm} (hne : r2 ≠ r1) (v : Vec256) :
    (st.setYmm r1 v).readYmm r2 = st.readYmm r2 := by
  simp [Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_ne _ hne]

private theorem uint64_ofNat_toUInt64 (n : Nat) (hn : n < 256) :
    (UInt8.ofNat n).toUInt64 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp [UInt8.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  omega

private theorem uint32_ofNat_toUInt32 (n : Nat) (hn : n < 256) :
    (UInt8.ofNat n).toUInt32 = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  simp [UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]
  omega

/-- **AVX2 Lowering Soundness (`v256`, Mode `0x04` `.modern`)**. -/
theorem lowerVec256_sound (sc : Avx2Scratch) (op : VecOp) (dst s1 s2 : Ymm)
    (hsc : sc.ok s1 s2) (code : List Avx2Instr) (res : Vec256) (st : Avx2State)
    (hlow : lowerVec256 sc op dst s1 s2 none = some code)
    (heval : evalVec256 op (st.readYmm s1) (st.readYmm s2) = some res) :
    ∃ st', execAvx2Seq code st = .ok st' ∧ st'.readYmm dst = res := by
  rcases hsc with ⟨h12, h13, h23, h1s1, h1s2, h2s1, h2s2, h3s1, h3s2⟩
  cases op with
  | load | store => simp [evalVec256] at heval
  | xor =>
      simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
      exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | and =>
      simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
      exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | or =>
      simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
      exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | shuffle =>
      simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
      exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | add lw =>
      cases lw <;> simp [lowerVec256] at hlow <;> subst hlow <;>
        simp [evalVec256] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | sub lw =>
      cases lw with
      | w8 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      | w32 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      | w16 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          refine ⟨_, rfl, ?_⟩
          simp only [avx2_readYmm_setYmm_eq,
            avx2_readYmm_setYmm_ne _ h12, avx2_readYmm_setYmm_ne _ h12.symm,
            avx2_readYmm_setYmm_ne _ h23,
            avx2_readYmm_setYmm_ne _ h1s1.symm, avx2_readYmm_setYmm_ne _ h1s2.symm,
            avx2_readYmm_setYmm_ne _ h2s1.symm, avx2_readYmm_setYmm_ne _ h2s2.symm,
            avx2_readYmm_setYmm_ne _ h3s1.symm]
          apply vec256_eq_of_lane16; intro k
          simp only [vec256Sub16, lane16_ofLanes16, lane16_vpaddw, lane16_vpmullw,
            lane16_cmpEq8_self]
          have hxor16 : lane16 (vec256Xor (st.readYmm s2) (vec256CmpEq8 (st.readYmm s1) (st.readYmm s1))) k =
              lane16 (st.readYmm s2) k ^^^ 0xFFFF := by
            rw [← lane16_cmpEq8_self (st.readYmm s1) k]
            apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
            intro b hb; simp [lane16, vec256Xor, hb]
          rw [hxor16, show (0xFFFF : UInt16) * 0xFFFF = 1 from by decide]
          exact uint16_sub_via_not_add _ _
      | w64 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          refine ⟨_, rfl, ?_⟩
          simp only [avx2_readYmm_setYmm_eq,
            avx2_readYmm_setYmm_ne _ h12, avx2_readYmm_setYmm_ne _ h12.symm,
            avx2_readYmm_setYmm_ne _ h23,
            avx2_readYmm_setYmm_ne _ h1s1.symm, avx2_readYmm_setYmm_ne _ h1s2.symm,
            avx2_readYmm_setYmm_ne _ h2s1.symm, avx2_readYmm_setYmm_ne _ h2s2.symm,
            avx2_readYmm_setYmm_ne _ h3s1.symm]
          apply vec256_eq_of_lane64; intro k
          simp only [vec256Sub64, lane64_ofLanes64, lane64_vpaddq, lane64_vpsrlq,
            lane64_vpxor, lane64_cmpEq8_self]
          rw [show shr64Lane (0xFFFFFFFFFFFFFFFF : UInt64) 63 = 1 from by decide]
          exact uint64_sub_via_not_add _ _
  | shl lw imm =>
      cases lw <;> simp [lowerVec256] at hlow
      · subst hlow; simp [evalVec256] at heval; subst heval; exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      · subst hlow; simp [evalVec256] at heval; subst heval; exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | shr lw imm =>
      cases lw <;> simp [lowerVec256] at hlow
      · subst hlow; simp [evalVec256] at heval; subst heval; exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      · subst hlow; simp [evalVec256] at heval; subst heval; exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
  | ror lw imm =>
      cases lw with
      | w8 | w16 => simp [lowerVec256] at hlow
      | w32 =>
          simp [evalVec256] at heval; subst heval; unfold lowerVec256 at hlow
          by_cases hs : imm.toNat % 32 = 0
          · have hbeq : (imm.toNat % 32 == 0) = true := beq_iff_eq.mpr hs
            simp only [hbeq, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩; rw [avx2_readYmm_setYmm_eq]
            apply vec256_eq_of_lane32; intro k
            simp [vec256Ror32, lane32_ofLanes32, ror32Lane, hs]
          · have hbeq : (imm.toNat % 32 == 0) = false := beq_false_of_ne hs
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩
            simp only [avx2_readYmm_setYmm_eq, avx2_readYmm_setYmm_ne _ h12,
              avx2_readYmm_setYmm_ne _ h1s1.symm]
            apply vec256_eq_of_lane32; intro k
            have hsLt : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
            have h1 : (UInt8.ofNat (imm.toNat % 32)).toNat = imm.toNat % 32 := by simp [UInt8.toNat_ofNat']; omega
            have h2 : (UInt8.ofNat (32 - imm.toNat % 32)).toNat = 32 - imm.toNat % 32 := by simp [UInt8.toNat_ofNat']; omega
            simp only [vec256Ror32, lane32_ofLanes32, lane32_vpor, Avx2.lane32_vpsrld, Avx2.lane32_vpslld,
              ror32Lane, hbeq, Bool.false_eq_true, ↓reduceIte, shr32Lane, shl32Lane, h1, h2,
              hsLt, show 32 - imm.toNat % 32 < 32 by omega,
              uint32_ofNat_toUInt32 _ (by omega : imm.toNat % 32 < 256),
              uint32_ofNat_toUInt32 _ (by omega : 32 - imm.toNat % 32 < 256)]
      | w64 =>
          simp [evalVec256] at heval; subst heval; unfold lowerVec256 at hlow
          by_cases hs : imm.toNat % 64 = 0
          · have hbeq : (imm.toNat % 64 == 0) = true := beq_iff_eq.mpr hs
            simp only [hbeq, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩; rw [avx2_readYmm_setYmm_eq]
            apply vec256_eq_of_lane64; intro k
            simp [vec256Ror64, lane64_ofLanes64, ror64Lane, hs]
          · have hbeq : (imm.toNat % 64 == 0) = false := beq_false_of_ne hs
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩
            simp only [avx2_readYmm_setYmm_eq, avx2_readYmm_setYmm_ne _ h12,
              avx2_readYmm_setYmm_ne _ h1s1.symm]
            apply vec256_eq_of_lane64; intro k
            have hsLt : imm.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
            have h1 : (UInt8.ofNat (imm.toNat % 64)).toNat = imm.toNat % 64 := by simp [UInt8.toNat_ofNat']; omega
            have h2 : (UInt8.ofNat (64 - imm.toNat % 64)).toNat = 64 - imm.toNat % 64 := by simp [UInt8.toNat_ofNat']; omega
            simp only [vec256Ror64, lane64_ofLanes64, lane64_vpor_256, lane64_vpsrlq, lane64_vpsllq,
              ror64Lane, hbeq, Bool.false_eq_true, ↓reduceIte, shr64Lane, shl64Lane, h1, h2,
              hsLt, show 64 - imm.toNat % 64 < 64 by omega,
              uint64_ofNat_toUInt64 _ (by omega : imm.toNat % 64 < 256),
              uint64_ofNat_toUInt64 _ (by omega : 64 - imm.toNat % 64 < 256)]
  | broadcast lw =>
      cases lw with
      | w8 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      | w16 => simp [lowerVec256] at hlow
      | w32 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          exact ⟨_, rfl, avx2_readYmm_setYmm_eq st dst _⟩
      | w64 =>
          simp [lowerVec256] at hlow; subst hlow; simp [evalVec256] at heval; subst heval
          refine ⟨_, rfl, ?_⟩
          simp only [avx2_readYmm_setYmm_eq]
          exact broadcast64_via_shuf_perm (st.readYmm s1)
  | aesenc | pclmulqdq _ | mull64 | permb => simp [lowerVec256] at hlow

private theorem lo128_evalVec256_eq_evalVec128 (op : VecOp) (a b : Vec256)
    (r128 : Vec128) (r256 : Vec256)
    (h1 : evalVec128 op (lo128 a) (lo128 b) = some r128)
    (h2 : evalVec256 op a b = some r256) :
    lo128 r256 = r128 := by
  have hl8 : ∀ (v : Vec256) (i : Fin 16), lane8_128 (lo128 v) i = lane8 v ⟨i.val, by omega⟩ := by
    intro v i; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro j hj; simp [lane8_128, lo128, lane8, hj, show 8 * i.val + j < 128 by omega]
  have hl16 : ∀ (v : Vec256) (i : Fin 8), lane16_128 (lo128 v) i = lane16 v ⟨i.val, by omega⟩ := by
    intro v i; apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro j hj; simp [lane16_128, lo128, lane16, hj, show 16 * i.val + j < 128 by omega]
  have hl32 : ∀ (v : Vec256) (i : Fin 4), lane32_128 (lo128 v) i = lane32 v ⟨i.val, by omega⟩ := by
    intro v i; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro j hj; simp [lane32_128, lo128, lane32, hj, show 32 * i.val + j < 128 by omega]
  have hl64 : ∀ (v : Vec256) (i : Fin 2), lane64_128 (lo128 v) i = lane64 v ⟨i.val, by omega⟩ := by
    intro v i; apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro j hj; simp [lane64_128, lo128, lane64, hj, show 64 * i.val + j < 128 by omega]
  have ext8 : ∀ (x y : Vec128), (∀ i : Fin 16, lane8_128 x i = lane8_128 y i) → x = y := by
    intro x y h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := congrArg (fun u : UInt8 => u.toBitVec.getLsbD (j % 8)) (h ⟨j / 8, by omega⟩)
    simpa [lane8_128, Nat.mod_lt _ (by omega : 0 < 8), show 8 * (j / 8) + j % 8 = j by omega] using this
  have ext16 : ∀ (x y : Vec128), (∀ i : Fin 8, lane16_128 x i = lane16_128 y i) → x = y := by
    intro x y h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := congrArg (fun u : UInt16 => u.toBitVec.getLsbD (j % 16)) (h ⟨j / 16, by omega⟩)
    simpa [lane16_128, Nat.mod_lt _ (by omega : 0 < 16), show 16 * (j / 16) + j % 16 = j by omega] using this
  have ext32 : ∀ (x y : Vec128), (∀ i : Fin 4, lane32_128 x i = lane32_128 y i) → x = y := by
    intro x y h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (j % 32)) (h ⟨j / 32, by omega⟩)
    simpa [lane32_128, Nat.mod_lt _ (by omega : 0 < 32), show 32 * (j / 32) + j % 32 = j by omega] using this
  have ext64 : ∀ (x y : Vec128), (∀ i : Fin 2, lane64_128 x i = lane64_128 y i) → x = y := by
    intro x y h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD (j % 64)) (h ⟨j / 64, by omega⟩)
    simpa [lane64_128, Nat.mod_lt _ (by omega : 0 < 64), show 64 * (j / 64) + j % 64 = j by omega] using this
  have o8 : ∀ (f : Fin 16 → UInt8) (k : Fin 16), lane8_128 (ofLanes8_128 f) k = f k := fun f k =>
    UInt8.toBitVec_inj.mp (by simpa [lane8_128, ofLanes8_128] using extractLsb'_concatLanes 8 16 (fun i => (f i).toBitVec) k)
  have o16 : ∀ (f : Fin 8 → UInt16) (k : Fin 8), lane16_128 (ofLanes16_128 f) k = f k := fun f k =>
    UInt16.toBitVec_inj.mp (by simpa [lane16_128, ofLanes16_128] using extractLsb'_concatLanes 16 8 (fun i => (f i).toBitVec) k)
  have o32 : ∀ (f : Fin 4 → UInt32) (k : Fin 4), lane32_128 (ofLanes32_128 f) k = f k := fun f k =>
    UInt32.toBitVec_inj.mp (by simpa [lane32_128, ofLanes32_128] using extractLsb'_concatLanes 32 4 (fun i => (f i).toBitVec) k)
  have o64 : ∀ (f : Fin 2 → UInt64) (k : Fin 2), lane64_128 (ofLanes64_128 f) k = f k := fun f k =>
    UInt64.toBitVec_inj.mp (by simpa [lane64_128, ofLanes64_128] using extractLsb'_concatLanes 64 2 (fun i => (f i).toBitVec) k)
  cases op with
  | load | store => simp [evalVec128] at h1
  | xor =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [lo128, vec256Xor, hj]
  | and =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [lo128, vec256And, hj]
  | or =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [lo128, vec256Or, hj]
  | add lw =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, vec256Add8, lane8_ofLanes8, hl8, hl8]
      · apply ext16; intro i; rw [hl16, o16, vec256Add16, lane16_ofLanes16, hl16, hl16]
      · apply ext32; intro i; rw [hl32, o32, vec256Add32, lane32_ofLanes32, hl32, hl32]
      · apply ext64; intro i; rw [hl64, o64, vec256Add64, lane64_ofLanes64, hl64, hl64]
  | sub lw =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, vec256Sub8, lane8_ofLanes8, hl8, hl8]
      · apply ext16; intro i; rw [hl16, o16, vec256Sub16, lane16_ofLanes16, hl16, hl16]
      · apply ext32; intro i; rw [hl32, o32, vec256Sub32, lane32_ofLanes32, hl32, hl32]
      · apply ext64; intro i; rw [hl64, o64, vec256Sub64, lane64_ofLanes64, hl64, hl64]
  | shl lw imm =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, lane8_ofLanes8, hl8]
      · apply ext16; intro i; rw [hl16, o16, lane16_ofLanes16, hl16]
      · apply ext32; intro i; rw [hl32, o32, vec256Shl32, lane32_ofLanes32, hl32]
      · apply ext64; intro i; rw [hl64, o64, vec256Shl64, lane64_ofLanes64, hl64]
  | shr lw imm =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, lane8_ofLanes8, hl8]
      · apply ext16; intro i; rw [hl16, o16, lane16_ofLanes16, hl16]
      · apply ext32; intro i; rw [hl32, o32, vec256Shr32, lane32_ofLanes32, hl32]
      · apply ext64; intro i; rw [hl64, o64, vec256Shr64, lane64_ofLanes64, hl64]
  | ror lw imm =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, lane8_ofLanes8, hl8]
      · apply ext16; intro i; rw [hl16, o16, lane16_ofLanes16, hl16]
      · apply ext32; intro i; rw [hl32, o32, vec256Ror32, lane32_ofLanes32, hl32]
      · apply ext64; intro i; rw [hl64, o64, vec256Ror64, lane64_ofLanes64, hl64]
  | shuffle =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      apply ext8; intro i
      rw [hl8, o8, vec256ShufB, lane8_ofLanes8]
      have hi16 : i.val < 16 := i.isLt
      simp only [hl8, hi16, ↓reduceIte, Nat.zero_add]
  | broadcast lw =>
      cases lw <;> simp [evalVec128] at h1 <;> simp [evalVec256] at h2 <;> subst h1 <;> subst h2
      · apply ext8; intro i; rw [hl8, o8, vec256Broadcast8, vec256Broadcast8Byte, lane8_ofLanes8, hl8]; rfl
      · apply ext16; intro i; rw [hl16, o16, vec256Broadcast16, lane16_ofLanes16, hl16]; rfl
      · apply ext32; intro i; rw [hl32, o32, vec256Broadcast32, vec256Broadcast32Word, lane32_ofLanes32, hl32]; rfl
      · apply ext64; intro i; rw [hl64, o64, vec256Broadcast64, lane64_ofLanes64, hl64]; rfl
  | aesenc =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      exact lo128_ofHalves128 _ _
  | pclmulqdq imm =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      exact lo128_ofHalves128 _ _
  | mull64 =>
      simp [evalVec128] at h1; simp [evalVec256] at h2; subst h1; subst h2
      apply ext64; intro i; rw [hl64, o64, lane64_ofLanes64, hl64, hl64]
  | permb => simp [evalVec128] at h1

/-- **128-bit Lowering Soundness (`v128` -> `Avx2Instr`)**. -/
theorem lowerVec128_sound (sc : Avx2Scratch) (op : VecOp) (dst s1 s2 : Ymm)
    (hsc : sc.ok s1 s2) (code : List Avx2Instr) (res128 : Vec128) (res256 : Vec256) (st : Avx2State)
    (hlow : lowerVec128 sc op dst s1 s2 none = some code)
    (heval128 : evalVec128 op (lo128 (st.readYmm s1)) (lo128 (st.readYmm s2)) = some res128)
    (heval256 : evalVec256 op (st.readYmm s1) (st.readYmm s2) = some res256) :
    ∃ st', execAvx2Seq code st = .ok st' ∧ lo128 (st'.readYmm dst) = res128 := by
  obtain ⟨st', hexec, hdst⟩ := lowerVec256_sound sc op dst s1 s2 hsc code res256 st hlow heval256
  exact ⟨st', hexec, hdst ▸ lo128_evalVec256_eq_evalVec128 op _ _ res128 res256 heval128 heval256⟩

private theorem avx512_readZmm_setZmm_eq (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).readZmm r = v := by
  simp [Avx512State.readZmm, Avx512State.setZmm]

private theorem avx512_readZmm_setZmm_ne (st : Avx512State) {r1 r2 : Zmm} (hne : r2 ≠ r1) (v : Vec512) :
    (st.setZmm r1 v).readZmm r2 = st.readZmm r2 := by
  simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]

private theorem vec512_eq_of_lane32 {a b : Vec512} (h : ∀ k : Fin 16, lane32_512 a k = lane32_512 b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (j % 32)) (h ⟨j / 32, by omega⟩)
  simpa [lane32_512, Nat.mod_lt _ (by omega : 0 < 32), show 32 * (j / 32) + j % 32 = j by omega] using this

/-- **AVX-512 Lowering Soundness (`v512`, Mode `0x04` `.avx512`)**. -/
theorem lowerVec512_sound (sc : Avx512Scratch) (op : VecOp) (dst s1 s2 : Zmm)
    (hsc : sc.ok s1) (code : List Avx512Instr) (res : Vec512) (st : Avx512State)
    (hlow : lowerVec512 sc op dst s1 s2 none = some code)
    (heval : evalVec512 op (st.readZmm s1) (st.readZmm s2) = some res) :
    ∃ st', execAvx512Seq code st = .ok st' ∧ st'.readZmm dst = res := by
  rcases hsc with ⟨h12, h1s1, _h2s1⟩
  cases op with
  | load | store => simp [evalVec512] at heval
  | xor =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | and =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | or =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | shuffle =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | add lw =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;>
        simp [evalVec512] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | sub lw =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;>
        simp [evalVec512] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | shl lw imm =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;>
        simp [evalVec512] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | shr lw imm =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;>
        simp [evalVec512] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | broadcast lw =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;>
        simp [evalVec512] at heval <;> subst heval <;>
        exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | aesenc =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | pclmulqdq imm =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | mull64 =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | permb =>
      simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
      exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
  | ror lw imm =>
      cases lw with
      | w8 | w16 => simp [lowerVec512] at hlow
      | w64 =>
          simp [lowerVec512] at hlow; subst hlow; simp [evalVec512] at heval; subst heval
          exact ⟨_, rfl, avx512_readZmm_setZmm_eq st dst _⟩
      | w32 =>
          simp [evalVec512] at heval; subst heval; unfold lowerVec512 at hlow
          by_cases hs : imm.toNat % 32 = 0
          · have hbeq : (imm.toNat % 32 == 0) = true := beq_iff_eq.mpr hs
            simp only [hbeq, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩; rw [avx512_readZmm_setZmm_eq]
            apply vec512_eq_of_lane32; intro k
            simp [vec512Ror32, lane32_512_ofLanes32_512, ror32Lane, hs]
          · have hbeq : (imm.toNat % 32 == 0) = false := beq_false_of_ne hs
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlow; subst hlow
            refine ⟨_, rfl, ?_⟩
            simp only [avx512_readZmm_setZmm_eq, avx512_readZmm_setZmm_ne _ h12,
              avx512_readZmm_setZmm_ne _ h1s1.symm]
            apply vec512_eq_of_lane32; intro k
            have hsLt : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
            have h1 : (UInt8.ofNat (imm.toNat % 32)).toNat = imm.toNat % 32 := by simp [UInt8.toNat_ofNat']; omega
            have h2 : (UInt8.ofNat (32 - imm.toNat % 32)).toNat = 32 - imm.toNat % 32 := by simp [UInt8.toNat_ofNat']; omega
            have hor32 : ∀ (x y : Vec512), lane32_512 (vec512Or x y) k = lane32_512 x k ||| lane32_512 y k := by
              intro x y; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
              intro b hb; simp [lane32_512, vec512Or, hb]
            simp only [vec512Ror32, lane32_512_ofLanes32_512, hor32, Avx512.lane32_vpsrld, Avx512.lane32_vpslld,
              ror32Lane, hbeq, Bool.false_eq_true, ↓reduceIte, shr32Lane, shl32Lane, h1, h2,
              hsLt, show 32 - imm.toNat % 32 < 32 by omega,
              uint32_ofNat_toUInt32 _ (by omega : imm.toNat % 32 < 256),
              uint32_ofNat_toUInt32 _ (by omega : 32 - imm.toNat % 32 < 256)]

/-! ## Kernel Exit Hygiene & Canonical Encoding Compatibility -/

theorem lowerVec256Kernel_zeroUpper (body : List Avx2Instr) (st st' : Avx2State)
    (h : execAvx2Seq (lowerVec256Kernel body) st = .ok st') (r : Ymm) :
    ∃ mid, execAvx2Seq body st = .ok mid ∧
      lo128 (st'.readYmm r) = lo128 (mid.readYmm r) ∧
      hi128 (st'.readYmm r) = 0 := by
  unfold lowerVec256Kernel withZeroUpperExit at h
  have hsplit : ∀ (xs : List Avx2Instr) (s : Avx2State),
      execAvx2Seq (xs ++ [.vzeroupper]) s = .ok st' →
      ∃ mid, execAvx2Seq xs s = .ok mid ∧ Avx2State.execInstr .vzeroupper mid = .ok st' := by
    intro xs
    induction xs with
    | nil => intro s hs; refine ⟨s, rfl, ?_⟩; cases hx : Avx2State.execInstr .vzeroupper s <;> simp [execAvx2Seq, bind, Except.bind, hx] at hs ⊢; exact hs
    | cons x rest ih =>
        intro s hs
        simp only [List.cons_append, execAvx2Seq, bind, Except.bind] at hs
        cases hx : Avx2State.execInstr x s with
        | error e => simp [hx] at hs
        | ok s1 =>
            simp [hx] at hs
            obtain ⟨mid, hm, hz⟩ := ih s1 hs
            exact ⟨mid, by simp [execAvx2Seq, hx, bind, Except.bind, hm], hz⟩
  obtain ⟨mid, hmid, hz⟩ := hsplit body st h
  simp only [Avx2State.execInstr, Except.ok.injEq] at hz
  subst hz
  exact ⟨mid, hmid, lo128_zeroUpper _, hi128_zeroUpper _⟩

private theorem execAvx512Seq_append_vzeroupper (xs : List Avx512Instr) (s st' : Avx512State)
    (hs : execAvx512Seq (xs ++ [.vzeroupper]) s = .ok st') :
    ∃ mid, execAvx512Seq xs s = .ok mid ∧ Avx512State.execInstr .vzeroupper mid = .ok st' := by
  induction xs generalizing s with
  | nil =>
      refine ⟨s, rfl, ?_⟩
      cases hx : Avx512State.execInstr .vzeroupper s <;>
        simp [execAvx512Seq, bind, Except.bind, hx] at hs ⊢
      exact hs
  | cons x rest ih =>
      simp only [List.cons_append, execAvx512Seq, bind, Except.bind] at hs
      cases hx : Avx512State.execInstr x s with
      | error e => simp [hx] at hs
      | ok s1 =>
          simp [hx] at hs
          obtain ⟨mid, hm, hz⟩ := ih s1 hs
          exact ⟨mid, by simp [execAvx512Seq, hx, bind, Except.bind, hm], hz⟩

theorem lowerVec512Kernel_zeroUpper (body : List Avx512Instr) (st st' : Avx512State)
    (h : execAvx512Seq (lowerVec512Kernel body) st = .ok st') (r : Zmm) (hlo : r.code < 16) :
    ∃ mid, execAvx512Seq body st = .ok mid ∧
      lo128Of512 (st'.readZmm r) = lo128Of512 (mid.readZmm r) ∧
      hi256 (st'.readZmm r) = 0 ∧
      hi128 (lo256 (st'.readZmm r)) = 0 := by
  unfold lowerVec512Kernel at h
  obtain ⟨mid, hmid, hz⟩ := execAvx512Seq_append_vzeroupper body st st' h
  exact ⟨mid, hmid,
    Avx512.vzeroupper_preserves_lo128 mid r st' hz,
    (vzeroupper_clears_upper mid r hlo st' hz).1,
    (vzeroupper_clears_upper mid r hlo st' hz).2⟩

theorem lowerVec512Kernel_preserves_high (body : List Avx512Instr) (st st' : Avx512State)
    (h : execAvx512Seq (lowerVec512Kernel body) st = .ok st') (r : Zmm) (hhi : 16 ≤ r.code) :
    ∃ mid, execAvx512Seq body st = .ok mid ∧
      st'.readZmm r = mid.readZmm r := by
  unfold lowerVec512Kernel at h
  obtain ⟨mid, hmid, hz⟩ := execAvx512Seq_append_vzeroupper body st st' h
  exact ⟨mid, hmid, Avx512.vzeroupper_preserves_high mid r hhi st' hz⟩

/-- AVX-512 lowers 64-bit lane rotation (`BLAKE2b-512` `R = 32, 24, 16, 63`) to a single `vprorqImm`. -/
theorem lowerVec512_ror64_single (sc : Avx512Scratch) (dst src : Zmm) (r : UInt8) :
    lowerVec512 sc (.ror .w64 r) dst src src none = some [.vprorqImm dst src r] := rfl

theorem lowerVec512_vaesenc_single (sc : Avx512Scratch) (dst s1 s2 : Zmm) :
    lowerVec512 sc .aesenc dst s1 s2 none = some [.vaesenc dst s1 s2] := rfl

theorem lowerVec512_vpclmulqdq_single (sc : Avx512Scratch) (dst s1 s2 : Zmm) (imm : UInt8) :
    lowerVec512 sc (.pclmulqdq imm) dst s1 s2 none = some [.vpclmulqdq dst s1 s2 imm] := rfl

theorem lowerVec512_vpmullq_single (sc : Avx512Scratch) (dst s1 s2 : Zmm) :
    lowerVec512 sc .mull64 dst s1 s2 none = some [.vpmullq dst s1 s2] := rfl

theorem lowerVec512_vpermb_single (sc : Avx512Scratch) (dst idx src : Zmm) :
    lowerVec512 sc .permb dst idx src none = some [.vpermb dst idx src] := rfl

theorem lowerVec128Crypto_aesenc_sound (a b : Vec128) :
    ∃ op, lowerVec128Crypto? .aesenc = some op ∧
      (desc op).vecSem = some (Table.vecBinSem Table.aesEnc) ∧
      evalVec128 .aesenc a b = some (Table.aesEnc a b) :=
  ⟨{ mn := .aesenc, w := .w64, form := .RM }, rfl, rfl, rfl⟩

theorem lowerVec128Crypto_pclmulqdq_sound (imm : UInt8) (a b : Vec128) :
    ∃ op, lowerVec128Crypto? (.pclmulqdq imm) = some op ∧
      (desc op).vecSem = some (Table.vecBinImmSem Table.pclmulqdqOp) ∧
      evalVec128 (.pclmulqdq imm) a b = some (Table.pclmulqdqOp a b imm.toUInt64) :=
  ⟨Op.pclmulqdqRRI8, rfl, rfl, rfl⟩

theorem lowerVec512_vaesenc_matches_aesEnc (state rk : Vec512) (k : Fin 4) :
    ∃ res, evalVec512 .aesenc state rk = some res ∧
      evalVec128 .aesenc (lane128_512 state k) (lane128_512 rk k) = some (lane128_512 res k) :=
  ⟨vec512AesEnc state rk, rfl, by simp [evalVec128, lane128_vaesenc]⟩

theorem lowerVec512_vpclmulqdq_matches_pclmulqdqOp (a b : Vec512) (imm : UInt8) (k : Fin 4) :
    ∃ res, evalVec512 (.pclmulqdq imm) a b = some res ∧
      evalVec128 (.pclmulqdq imm) (lane128_512 a k) (lane128_512 b k) = some (lane128_512 res k) :=
  ⟨vec512Pclmulqdq a b imm, rfl, by simp [evalVec128, lane128_vpclmulqdq]⟩

theorem lowerVec256_canonical (sc : Avx2Scratch) (op : VecOp) (dst s1 s2 : Ymm)
    (addr? : Option MemAddr) (hcan : ∀ a, addr? = some a → a.canonical = true)
    (code : List Avx2Instr) (hlow : lowerVec256 sc op dst s1 s2 addr? = some code) :
    ∀ i ∈ code, i.canonical = true := by
  intro i hi
  cases op with
  | load =>
      cases addr? with
      | none => simp [lowerVec256] at hlow
      | some a =>
          simp [lowerVec256] at hlow; subst hlow; simp at hi; subst hi
          simpa [Avx2Instr.canonical] using hcan a rfl
  | store =>
      cases addr? with
      | none => simp [lowerVec256] at hlow
      | some a =>
          simp [lowerVec256] at hlow; subst hlow; simp at hi; subst hi
          simpa [Avx2Instr.canonical] using hcan a rfl
  | add lw => cases lw <;> simp [lowerVec256] at hlow <;> subst hlow <;> simp_all [Avx2Instr.canonical]
  | sub lw =>
      cases lw <;> simp [lowerVec256] at hlow <;> subst hlow
      all_goals (simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
  | xor | and | or | shuffle =>
      simp [lowerVec256] at hlow; subst hlow; simp_all [Avx2Instr.canonical]
  | shl lw _ | shr lw _ =>
      cases lw <;> simp [lowerVec256] at hlow <;> subst hlow <;> simp_all [Avx2Instr.canonical]
  | ror lw _ =>
      cases lw <;> simp [lowerVec256] at hlow
      · split at hlow <;> (simp only [Option.some.injEq] at hlow; subst hlow; simp at hi)
        · subst hi; rfl
        · rcases hi with rfl | rfl | rfl <;> rfl
      · split at hlow <;> (simp only [Option.some.injEq] at hlow; subst hlow; simp at hi)
        · subst hi; rfl
        · rcases hi with rfl | rfl | rfl <;> rfl
  | broadcast lw =>
      cases lw <;> simp [lowerVec256] at hlow <;> subst hlow <;> simp at hi
      · subst hi; rfl
      · subst hi; rfl
      · rcases hi with rfl | rfl <;> rfl
  | aesenc | pclmulqdq _ | mull64 | permb => simp [lowerVec256] at hlow

theorem lowerVec512_canonical (sc : Avx512Scratch) (op : VecOp) (dst s1 s2 : Zmm)
    (addr? : Option MemAddr) (hcan : ∀ a, addr? = some a → a.canonical = true)
    (code : List Avx512Instr) (hlow : lowerVec512 sc op dst s1 s2 addr? = some code) :
    ∀ i ∈ code, i.canonical = true := by
  intro i hi
  cases op with
  | load =>
      cases addr? with
      | none => simp [lowerVec512] at hlow
      | some a =>
          simp [lowerVec512] at hlow; subst hlow; simp at hi; subst hi
          simpa [Avx512Instr.canonical] using hcan a rfl
  | store =>
      cases addr? with
      | none => simp [lowerVec512] at hlow
      | some a =>
          simp [lowerVec512] at hlow; subst hlow; simp at hi; subst hi
          simpa [Avx512Instr.canonical] using hcan a rfl
  | add lw => cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;> simp_all [Avx512Instr.canonical]
  | sub lw => cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;> simp_all [Avx512Instr.canonical]
  | xor | and | or | shuffle =>
      simp [lowerVec512] at hlow; subst hlow; simp_all [Avx512Instr.canonical]
  | shl lw _ | shr lw _ =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;> simp_all [Avx512Instr.canonical]
  | ror lw _ =>
      cases lw <;> simp [lowerVec512] at hlow
      · split at hlow <;> (simp only [Option.some.injEq] at hlow; subst hlow; simp at hi)
        · subst hi; rfl
        · rcases hi with rfl | rfl | rfl <;> rfl
      · subst hlow; simp at hi; subst hi; rfl
  | broadcast lw =>
      cases lw <;> simp [lowerVec512] at hlow <;> subst hlow <;> simp_all [Avx512Instr.canonical]
  | aesenc | pclmulqdq _ | mull64 | permb =>
      simp [lowerVec512] at hlow; subst hlow; simp_all [Avx512Instr.canonical]

end IxCC.X86.Avx2.LowerVec
