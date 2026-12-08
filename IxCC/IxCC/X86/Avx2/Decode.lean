import IxCC.X86.Avx2.Semantics
import IxCC.X86.Decode

/-!
# Independent VEX 2-Byte (`C5`) & 3-Byte (`C4`) Decoder & `ByteEval`-Style Runner (`IxCC.X86.Avx2.Decode`)

Independently parses x86-64 VEX 2-byte (`C5`) and 3-byte (`C4`) prefixes, opcode bytes,
ModRM/SIB/displacement operands (reusing `IxCC.X86.Decode.memory`), and trailing `imm8`
bytes into `Avx2Instr`. Imports NEITHER `Avx2.Encode` NOR `X86.Encode`.

Also defines the `ByteEval`-style single-step (`Avx2State.step`) and multi-step
(`Avx2State.run`) byte-stream evaluators over `ByteArray` code buffers.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86

/-! ## Independent VEX Prefix Parser -/

/-- Decoded VEX prefix fields parsed directly from byte streams (independent of `Encode`). -/
structure DecodedVex where
  /-- Opcode escape map: `1 = 0F`, `2 = 0F38`, `3 = 0F3A`. -/
  map : Nat
  /-- Mandatory prefix: `0 = none`, `1 = 66`, `2 = F3`, `3 = F2`. -/
  pp : Nat
  l : Bool
  w : Bool
  r : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Parse a 2-byte (`0xC5`) or 3-byte (`0xC4`) VEX prefix. Rejects unknown escape maps
(`mmmmm ∉ {1, 2, 3}`) and non-VEX leading bytes. -/
def parseVex : Decode.Parser DecodedVex := do
  let b0 ← Decode.byte
  if b0 == 0xC5 then
    let b1 ← Decode.byte
    let n := b1.toNat
    pure {
      map := 1
      pp := n % 4
      l := (n / 4) % 2 == 1
      w := false
      r := n / 128 == 0
      x := false
      b := false
      vvvv := 15 - (n / 8) % 16
    }
  else if b0 == 0xC4 then
    let b1 ← Decode.byte
    let b2 ← Decode.byte
    let n1 := b1.toNat
    let n2 := b2.toNat
    let map := n1 % 32
    if map == 1 || map == 2 || map == 3 then
      pure {
        map
        pp := n2 % 4
        l := (n2 / 4) % 2 == 1
        w := n2 / 128 == 1
        r := n1 / 128 == 0
        x := (n1 / 64) % 2 == 0
        b := (n1 / 32) % 2 == 0
        vvvv := 15 - (n2 / 8) % 16
      }
    else
      Decode.fail
  else
    Decode.fail

/-! ## Independent AVX2 Instruction Parser -/

/-- Parse one `Avx2Instr` from the front of a byte stream, returning `(instr, remainingBytes)`. -/
def decode : Decode.Parser Avx2Instr := do
  let v ← parseVex
  let op ← Decode.byte
  if v.w then Decode.fail
  else if !v.l then
    if v.map == 1 && v.pp == 0 && op == 0x77 && !v.r && !v.x && !v.b && v.vvvv == 0 then
      pure .vzeroupper
    else
      Decode.fail
  else
    let modrm ← Decode.byte
    let mode := Decode.modMode modrm
    let regLow := Decode.modReg modrm
    let rmLow := Decode.modRM modrm
    if mode == 3 then
      if v.x then Decode.fail
      else
        let rm ← Decode.lift (Ymm.ofBits v.b rmLow)
        match v.map, v.pp, op.toNat with
        | 1, 2, 0x6F =>
            if v.vvvv == 0 then
              let dst ← Decode.lift (Ymm.ofBits v.r regLow)
              pure (.vmovdquRR dst rm)
            else Decode.fail
        | 1, 1, 0x6F =>
            if v.vvvv == 0 then
              let dst ← Decode.lift (Ymm.ofBits v.r regLow)
              pure (.vmovdqaRR dst rm)
            else Decode.fail
        | 1, 1, 0xFE =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpaddd dst src1 rm)
        | 1, 1, 0xD4 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpaddq dst src1 rm)
        | 1, 1, 0xFA =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpsubd dst src1 rm)
        | 1, 1, 0xEF =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpxor dst src1 rm)
        | 1, 1, 0xDB =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpand dst src1 rm)
        | 1, 1, 0xEB =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpor dst src1 rm)
        | 1, 1, 0x72 =>
            if v.r then Decode.fail
            else
              let dst ← Decode.lift (Ymm.ofCode? v.vvvv)
              let imm ← Decode.byte
              if regLow == 6 then pure (.vpslldImm dst rm imm)
              else if regLow == 2 then pure (.vpsrldImm dst rm imm)
              else Decode.fail
        | 1, 1, 0x73 =>
            if v.r then Decode.fail
            else
              let dst ← Decode.lift (Ymm.ofCode? v.vvvv)
              let imm ← Decode.byte
              if regLow == 6 then pure (.vpsllqImm dst rm imm)
              else if regLow == 2 then pure (.vpsrlqImm dst rm imm)
              else Decode.fail
        | 1, 1, 0x70 =>
            if v.vvvv == 0 then
              let dst ← Decode.lift (Ymm.ofBits v.r regLow)
              let imm ← Decode.byte
              pure (.vpshufd dst rm imm)
            else Decode.fail
        | 2, 1, 0x00 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpshufb dst src1 rm)
        | 2, 1, 0x58 =>
            if v.vvvv == 0 then
              let dst ← Decode.lift (Ymm.ofBits v.r regLow)
              pure (.vpbroadcastdRR dst rm)
            else Decode.fail
        | 3, 1, 0x46 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            let imm ← Decode.byte
            pure (.vperm2i128 dst src1 rm imm)
        | 1, 1, 0xFC =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpaddb dst src1 rm)
        | 1, 1, 0xF8 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpsubb dst src1 rm)
        | 1, 1, 0x74 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpcmpeqb dst src1 rm)
        | 1, 1, 0x64 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpcmpgtb dst src1 rm)
        | 2, 1, 0x78 =>
            if v.vvvv == 0 then
              let dst ← Decode.lift (Ymm.ofBits v.r regLow)
              pure (.vpbroadcastbRR dst rm)
            else Decode.fail
        | 1, 1, 0xFD =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpaddw dst src1 rm)
        | 1, 1, 0xD5 =>
            let dst ← Decode.lift (Ymm.ofBits v.r regLow)
            let src1 ← Decode.lift (Ymm.ofCode? v.vvvv)
            pure (.vpmullw dst src1 rm)
        | _, _, _ => Decode.fail
    else
      if v.vvvv != 0 then Decode.fail
      else
        let rex : Decode.Rex := ⟨false, v.r, v.x, v.b⟩
        let addr ← Decode.memory rex modrm
        let reg ← Decode.lift (Ymm.ofBits v.r regLow)
        match v.map, v.pp, op.toNat with
        | 1, 2, 0x6F => pure (.vmovdquLoad reg addr)
        | 1, 2, 0x7F => pure (.vmovdquStore addr reg)
        | 1, 1, 0x6F => pure (.vmovdqaLoad reg addr)
        | 1, 1, 0x7F => pure (.vmovdqaStore addr reg)
        | 2, 1, 0x58 => pure (.vpbroadcastdMem reg addr)
        | 2, 1, 0x78 => pure (.vpbroadcastbMem reg addr)
        | _, _, _ => Decode.fail

/-- Result of decoding an AVX2 instruction at a byte offset: instruction and byte length. -/
structure DecodedAvx2 where
  instr : Avx2Instr
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Decode one `Avx2Instr` starting at byte offset `offset` inside `text : ByteArray`. -/
def decodeAt (text : ByteArray) (offset : Nat) : Option DecodedAvx2 :=
  if offset ≤ text.size then
    let sliceBytes := (text.extract offset text.size).toList
    match decode sliceBytes with
    | some (instr, rest) => some { instr, length := sliceBytes.length - rest.length }
    | none => none
  else
    none

/-! ## `ByteEval`-Style AVX2 State-Transition Step & Multi-Step Runner -/

namespace Avx2State

/-- Decode the instruction at `st.rip - textBase`, execute it via `execInstr`, and advance
`rip` by the exact decoded byte length. -/
def step (text : ByteArray) (textBase : Word) (st : Avx2State) : Except Avx2Fault Avx2State :=
  match decodeAt text (st.rip - textBase).toNat with
  | none => .error (.decode st.rip)
  | some d => do
      let next ← st.execInstr d.instr
      pure { next with rip := st.rip + UInt64.ofNat d.length }

/-- Execute `fuel` sequential AVX2 instructions from `text` at `textBase`. -/
def run (text : ByteArray) (textBase : Word) : Nat → Avx2State → Except Avx2Fault Avx2State
  | 0, st => .ok st
  | fuel + 1, st => do
      let next ← st.step text textBase
      next.run text textBase fuel

end Avx2State

end IxCC.X86.Avx2
