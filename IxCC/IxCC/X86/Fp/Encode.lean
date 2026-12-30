import IxCC.X86.Fp.Semantics
import IxCC.X86.EncodeMemory

/-!
# Intel SDM Encoder for SSE2/FMA3/AVX2/AVX-512 FP & MXCSR (`IxCC.X86.Fp.Encode`)

Encodes every `FpInstr` into exact x86-64 machine code bytes:
- **SSE2 / legacy**: optional mandatory prefix (`66`/`F3`/`F2`), optional REX
  (`40..4F`, emitted iff `r ∨ x ∨ b`), `0F`, opcode, ModRM/SIB/disp.
- **FMA3 & AVX2 256-bit FP**: 3-byte VEX (`0xC4`) prefix with exact inverted
  `R`/`X`/`B`/`vvvv`, `mmmmm`, `W`, `L`, `pp`.
- **AVX-512 512-bit FP**: 4-byte EVEX (`0x62`) prefix with `LL = 2`, `z = 0`,
  `b = 0`, `aaa = 0`, and compressed `disp8 * 64` / `disp32` memory operands.
- **MXCSR control**: `ldmxcsr` (`0F AE /2`), `stmxcsr` (`0F AE /3`), with
  optional REX for `r8..r15` base/index registers.
-/

set_option autoImplicit false

namespace IxCC.X86.Fp

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Encode

/-! ## Prefix Helpers -/

def xmmLo (x : XMM) : Nat := xmmIdx x % 8
def xmmHi (x : XMM) : Bool := xmmIdx x / 8 == 1

/-- Emit a minimal REX prefix byte only when at least one of `r`, `x`, `b` is set. -/
def optRex (r x b : Bool) : List UInt8 :=
  if r || x || b then [rexByte false r x b] else []

/-- Legacy mandatory SSE prefix. -/
inductive SsePrefix where
  | none
  | p66
  | pF3
  | pF2
  deriving BEq, DecidableEq, Repr

def SsePrefix.bytes : SsePrefix → List UInt8
  | .none => []
  | .p66  => [0x66]
  | .pF3  => [0xF3]
  | .pF2  => [0xF2]

def encodeSseRR (pfx : SsePrefix) (opcode : UInt8) (dst src : XMM) : List UInt8 :=
  pfx.bytes ++ optRex (xmmHi dst) false (xmmHi src) ++ [0x0F, opcode, modRM 3 (xmmLo dst) (xmmLo src)]

def encodeSseMem (pfx : SsePrefix) (opcode : UInt8) (reg : XMM) (addr : MemAddr) : List UInt8 :=
  let tail := memoryTail (xmmLo reg) addr
  pfx.bytes ++ optRex (xmmHi reg) tail.rexX tail.rexB ++ [0x0F, opcode] ++ tail.bytes

/-- Encode `0F AE /ext m32` (`ext = 2` for `ldmxcsr`, `ext = 3` for `stmxcsr`). -/
def encodeMxcsr (ext : Nat) (addr : MemAddr) : List UInt8 :=
  let tail := memoryTail ext addr
  optRex false tail.rexX tail.rexB ++ [0x0F, 0xAE] ++ tail.bytes

/-! ## 3-Byte VEX (`0xC4`) Encoder -/

structure FpVex3 where
  map : Nat      -- 1 = 0F, 2 = 0F38, 3 = 0F3A
  pp : Nat       -- 0 = none, 1 = 66, 2 = F3, 3 = F2
  l : Bool
  w : Bool
  r : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  deriving BEq, DecidableEq, Repr

/-- Always emits 3-byte VEX `[0xC4, b1, b2]`. -/
def encodeVex3 (v : FpVex3) : List UInt8 :=
  let b1 :=
    (if v.r then 0 else 128) +
    (if v.x then 0 else 64) +
    (if v.b then 0 else 32) +
    (v.map % 32)
  let b2 :=
    (if v.w then 128 else 0) +
    8 * (15 - v.vvvv % 16) +
    (if v.l then 4 else 0) +
    (v.pp % 4)
  [0xC4, UInt8.ofNat b1, UInt8.ofNat b2]

def encodeVex3XmmRR (map pp : Nat) (w : Bool) (opcode : UInt8) (dst s1 s2 : XMM) : List UInt8 :=
  encodeVex3 { map, pp, l := false, w, r := xmmHi dst, x := false, b := xmmHi s2, vvvv := xmmIdx s1 } ++
  [opcode, modRM 3 (xmmLo dst) (xmmLo s2)]

def encodeVex3YmmRR (map pp : Nat) (w : Bool) (opcode : UInt8) (dst s1 s2 : Ymm) : List UInt8 :=
  encodeVex3 { map, pp, l := true, w, r := dst.hiBit, x := false, b := s2.hiBit, vvvv := s1.code } ++
  [opcode, modRM 3 dst.loBit s2.loBit]

def encodeVex3YmmUnaryRR (map pp : Nat) (w : Bool) (opcode : UInt8) (dst src : Ymm) : List UInt8 :=
  encodeVex3 { map, pp, l := true, w, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 } ++
  [opcode, modRM 3 dst.loBit src.loBit]

def encodeVex3YmmMem (map pp : Nat) (w : Bool) (opcode : UInt8) (reg : Ymm) (addr : MemAddr) : List UInt8 :=
  let tail := memoryTail reg.loBit addr
  encodeVex3 { map, pp, l := true, w, r := reg.hiBit, x := tail.rexX, b := tail.rexB, vvvv := 0 } ++
  [opcode] ++ tail.bytes

/-! ## 4-Byte EVEX (`0x62`) Encoder -/

structure FpEvex where
  map : Nat      -- 1 = 0F, 2 = 0F38, 3 = 0F3A
  pp : Nat       -- 0 = none, 1 = 66, 2 = F3, 3 = F2
  w : Bool
  r : Bool
  rp : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  vp : Bool
  deriving BEq, DecidableEq, Repr

/-- Emit 4-byte EVEX `[0x62, P0, P1, P2]` with `LL = 2` (512-bit), `z = 0`, `bcast = 0`, `aaa = 0`. -/
def encodeFpEvex (e : FpEvex) : List UInt8 :=
  let p0 :=
    (if e.r then 0 else 128) +
    (if e.x then 0 else 64) +
    (if e.b then 0 else 32) +
    (if e.rp then 0 else 16) +
    (e.map % 8)
  let p1 :=
    (if e.w then 128 else 0) +
    8 * (15 - e.vvvv % 16) +
    4 +
    (e.pp % 4)
  let p2 := 64 + (if e.vp then 0 else 8)
  [0x62, UInt8.ofNat p0, UInt8.ofNat p1, UInt8.ofNat p2]

def fpEvexDisp8? (d : Imm32) : Option UInt8 :=
  let n := d.toNat
  if n % 64 == 0 && n < 128 * 64 then
    some (UInt8.ofNat (n / 64))
  else if (2 ^ 32 - n) % 64 == 0 && 2 ^ 32 - n ≤ 128 * 64 then
    some (UInt8.ofNat (256 - (2 ^ 32 - n) / 64))
  else
    none

def fpEvexDispMode (baseLow : Nat) (d : Imm32) : Nat × List UInt8 :=
  if d == 0 && baseLow != 5 then (0, [])
  else match fpEvexDisp8? d with
    | some b => (1, [b])
    | none => (2, le 4 d.toUInt64)

structure FpEvexTail where
  rexX : Bool := false
  rexB : Bool := false
  bytes : List UInt8 := []

def fpEvexMemTail (regField : Nat) (addr : MemAddr) : FpEvexTail :=
  let indexCode := addr.index.map indexRegCode
  let indexLow := match indexCode with | none => 4 | some c => registerLow c
  let rexX := match indexCode with | none => false | some c => registerExtended c
  match addr.base with
  | none =>
      { rexX
        bytes := [modRM 0 regField 4, sib (scaleBits addr.scale) indexLow 5] ++
          le 4 addr.displacement.toUInt64 }
  | some base =>
      let baseCode := gprCode base
      let baseLow := registerLow baseCode
      let (mode, db) := fpEvexDispMode baseLow addr.displacement
      if addr.index.isSome || baseLow == 4 then
        { rexX
          rexB := registerExtended baseCode
          bytes := [modRM mode regField 4, sib (scaleBits addr.scale) indexLow baseLow] ++ db }
      else
        { rexB := registerExtended baseCode
          bytes := modRM mode regField baseLow :: db }

def encodeEvexZmmRR (map pp : Nat) (w : Bool) (opcode : UInt8) (dst s1 s2 : Zmm) : List UInt8 :=
  encodeFpEvex {
    map, pp, w
    r := dst.hiBit, rp := dst.extBit
    x := s2.extBit, b := s2.hiBit
    vvvv := s1.vvvv4, vp := s1.extBit
  } ++ [opcode, modRM 3 dst.loBit s2.loBit]

def encodeEvexZmmMem (map pp : Nat) (w : Bool) (opcode : UInt8) (reg : Zmm) (addr : MemAddr) : List UInt8 :=
  let tail := fpEvexMemTail reg.loBit addr
  encodeFpEvex {
    map, pp, w
    r := reg.hiBit, rp := reg.extBit
    x := tail.rexX, b := tail.rexB
    vvvv := 0, vp := false
  } ++ [opcode] ++ tail.bytes

/-! ## Top-Level Instruction Encoder -/

/-- Encode any `FpInstr` into exact Intel SDM x86-64 machine code bytes. -/
def encode : FpInstr → List UInt8
  -- SSE2 scalar arithmetic
  | .addss d s        => encodeSseRR .pF3 0x58 d s
  | .addsd d s        => encodeSseRR .pF2 0x58 d s
  | .subss d s        => encodeSseRR .pF3 0x5C d s
  | .subsd d s        => encodeSseRR .pF2 0x5C d s
  | .mulss d s        => encodeSseRR .pF3 0x59 d s
  | .mulsd d s        => encodeSseRR .pF2 0x59 d s
  | .divss d s        => encodeSseRR .pF3 0x5E d s
  | .divsd d s        => encodeSseRR .pF2 0x5E d s
  | .sqrtss d s       => encodeSseRR .pF3 0x51 d s
  | .sqrtsd d s       => encodeSseRR .pF2 0x51 d s
  -- SSE2 scalar & packed moves
  | .movssRR d s      => encodeSseRR .pF3 0x10 d s
  | .movssLoad d a    => encodeSseMem .pF3 0x10 d a
  | .movssStore a s   => encodeSseMem .pF3 0x11 s a
  | .movsdRR d s      => encodeSseRR .pF2 0x10 d s
  | .movsdLoad d a    => encodeSseMem .pF2 0x10 d a
  | .movsdStore a s   => encodeSseMem .pF2 0x11 s a
  | .movupsRR d s     => encodeSseRR .none 0x10 d s
  | .movupsLoad d a   => encodeSseMem .none 0x10 d a
  | .movupsStore a s  => encodeSseMem .none 0x11 s a
  | .movupdRR d s     => encodeSseRR .p66 0x10 d s
  | .movupdLoad d a   => encodeSseMem .p66 0x10 d a
  | .movupdStore a s  => encodeSseMem .p66 0x11 s a
  -- FMA3 (3-byte VEX `0xC4`, map `0F38`, `pp = 66`)
  | .vfmadd213ss d s1 s2 => encodeVex3XmmRR 2 1 false 0xA9 d s1 s2
  | .vfmadd213sd d s1 s2 => encodeVex3XmmRR 2 1 true  0xA9 d s1 s2
  | .vfmadd213ps d s1 s2 => encodeVex3YmmRR 2 1 false 0xA8 d s1 s2
  | .vfmadd213pd d s1 s2 => encodeVex3YmmRR 2 1 true  0xA8 d s1 s2
  -- AVX2 256-bit FP (3-byte VEX `0xC4`, map `0F`, `L = 1`)
  | .vaddps d s1 s2   => encodeVex3YmmRR 1 0 false 0x58 d s1 s2
  | .vaddpd d s1 s2   => encodeVex3YmmRR 1 1 false 0x58 d s1 s2
  | .vmulps d s1 s2   => encodeVex3YmmRR 1 0 false 0x59 d s1 s2
  | .vmulpd d s1 s2   => encodeVex3YmmRR 1 1 false 0x59 d s1 s2
  | .vmovupsRR d s    => encodeVex3YmmUnaryRR 1 0 false 0x10 d s
  | .vmovupsLoad d a  => encodeVex3YmmMem 1 0 false 0x10 d a
  | .vmovupsStore a s => encodeVex3YmmMem 1 0 false 0x11 s a
  -- AVX-512 512-bit FP (4-byte EVEX `0x62`, `LL = 2`)
  | .vaddps512 d s1 s2      => encodeEvexZmmRR 1 0 false 0x58 d s1 s2
  | .vaddpd512 d s1 s2      => encodeEvexZmmRR 1 1 true  0x58 d s1 s2
  | .vmulps512 d s1 s2      => encodeEvexZmmRR 1 0 false 0x59 d s1 s2
  | .vmulpd512 d s1 s2      => encodeEvexZmmRR 1 1 true  0x59 d s1 s2
  | .vfmadd213ps512 d s1 s2 => encodeEvexZmmRR 2 1 false 0xA8 d s1 s2
  | .vfmadd213pd512 d s1 s2 => encodeEvexZmmRR 2 1 true  0xA8 d s1 s2
  | .vmovups512Load d a     => encodeEvexZmmMem 1 0 false 0x10 d a
  | .vmovups512Store a s    => encodeEvexZmmMem 1 0 false 0x11 s a
  -- MXCSR control
  | .ldmxcsr a        => encodeMxcsr 2 a
  | .stmxcsr a        => encodeMxcsr 3 a

def encodeSeq (ins : List FpInstr) : ByteArray :=
  ⟨(ins.flatMap encode).toArray⟩

end IxCC.X86.Fp
