import IxCC.X86.Avx2.Avx512.Semantics
import IxCC.X86.Decode

/-!
# Independent 4-Byte EVEX (`0x62`) Decoder & Runner (`IxCC.X86.Avx2.Avx512.Decode`)

Independently parses x86-64 4-byte EVEX (`0x62`) prefixes (plus 2-byte VEX `C5 F8 77`
for `vzeroupper`), opcode bytes, ModRM/SIB/compressed-`disp8*N`/disp32 operands, and
trailing `imm8` bytes into `Avx512Instr`. Imports NEITHER `Avx512.Encode` NOR `X86.Encode`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512

open IxCC.X86
open IxCC.X86.Avx2

/-! ## Independent EVEX Prefix Parser -/

structure DecodedEvex where
  map : Nat
  pp : Nat
  w : Bool
  ll : Nat
  z : Bool
  bcast : Bool
  r : Bool
  rp : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  vp : Bool
  aaa : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Parse a 4-byte EVEX prefix starting with `0x62`. Strictly validates `P0[3] = 0`,
`mmm ∈ {1, 2, 3}`, and `P1[2] = 1`. -/
def parseEvex : Decode.Parser DecodedEvex := do
  let b0 ← Decode.byte
  if b0 != 0x62 then Decode.fail
  let p0 ← Decode.byte
  let p1 ← Decode.byte
  let p2 ← Decode.byte
  let n0 := p0.toNat
  let n1 := p1.toNat
  let n2 := p2.toNat
  let map := n0 % 8
  let bit3 := (n0 / 8) % 2
  let p1bit2 := (n1 / 4) % 2
  if bit3 == 0 && (map == 1 || map == 2 || map == 3) && p1bit2 == 1 then
    pure {
      map
      pp := n1 % 4
      w := n1 / 128 == 1
      ll := (n2 / 32) % 4
      z := n2 / 128 == 1
      bcast := (n2 / 16) % 2 == 1
      r := n0 / 128 == 0
      rp := (n0 / 16) % 2 == 0
      x := (n0 / 64) % 2 == 0
      b := (n0 / 32) % 2 == 0
      vvvv := 15 - (n1 / 8) % 16
      vp := (n2 / 8) % 2 == 0
      aaa := n2 % 8
    }
  else
    Decode.fail

/-! ## Independent EVEX Memory Operand Parser -/

/-- Expand a signed EVEX compressed `disp8` byte by factor `dispScale` (mod `2^32`). -/
def evexDisp8Val (dispScale : Nat) (b : UInt8) : Imm32 :=
  let n := b.toNat
  UInt32.ofNat ((if n < 128 then n * dispScale else 2 ^ 32 - (256 - n) * dispScale) % 2 ^ 32)

def evexDisplacement (dispScale : Nat) (mode : Nat) : Decode.Parser Imm32 :=
  if mode == 0 then pure 0
  else if mode == 1 then do
    let b ← Decode.byte
    pure (evexDisp8Val dispScale b)
  else if mode == 2 then do
    let v ← Decode.readLE 4
    pure (UInt32.ofNat v)
  else
    Decode.fail

def decodeEvexMemory (dispScale : Nat) (rexX rexB : Bool) (modrm : UInt8) : Decode.Parser MemAddr := do
  let mode := Decode.modMode modrm
  if mode == 3 then Decode.fail
  else if Decode.modRM modrm == 4 then
    let sib ← Decode.byte
    let index ← Decode.lift (Decode.index rexX (Decode.modReg sib))
    let scale ← Decode.lift (Decode.scale (Decode.modMode sib))
    if index.isNone && scale != .one then Decode.fail
    else if mode == 0 && Decode.modRM sib == 5 then
      if rexB then Decode.fail
      else do
        let v ← Decode.readLE 4
        pure { base := none, index, scale, displacement := UInt32.ofNat v }
    else do
      let base ← Decode.lift (Decode.register rexB (Decode.modRM sib))
      let displacement ← evexDisplacement dispScale mode
      pure { base := some base, index, scale, displacement }
  else if rexX then Decode.fail
  else if mode == 0 && Decode.modRM modrm == 5 then Decode.fail
  else do
    let base ← Decode.lift (Decode.register rexB (Decode.modRM modrm))
    let displacement ← evexDisplacement dispScale mode
    pure { base := some base, displacement }

/-! ## Independent AVX-512 Instruction Parser -/

def decode : Decode.Parser Avx512Instr := fun bytes =>
  match bytes with
  | 0xC5 :: 0xF8 :: 0x77 :: rest => some (.vzeroupper, rest)
  | _ => ((do
      let e ← parseEvex
      let op ← Decode.byte
      if e.z || e.ll != 2 || e.bcast || e.aaa != 0 then Decode.fail
      let modrm ← Decode.byte
      let mode := Decode.modMode modrm
      let regLow := Decode.modReg modrm
      let rmLow := Decode.modRM modrm
      if mode == 3 then
        let rm ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        match e.map, e.pp, e.w, op.toNat with
        | 1, 2, true, 0x6F =>
            if !e.vp && e.vvvv == 0 then
              let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
              pure (.vmovdqu64RR dst rm)
            else Decode.fail
        | 1, 1, true, 0x6F =>
            if !e.vp && e.vvvv == 0 then
              let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
              pure (.vmovdqa64RR dst rm)
            else Decode.fail
        | 1, 1, true, 0xD4 =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpaddq dst s1 rm)
        | 1, 1, true, 0xFB =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpsubq dst s1 rm)
        | 1, 1, false, 0xFE =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpaddd dst s1 rm)
        | 1, 1, false, 0xFA =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpsubd dst s1 rm)
        | 1, 1, false, 0xFC =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpaddb dst s1 rm)
        | 1, 1, false, 0xF8 =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpsubb dst s1 rm)
        | 1, 1, true, 0xEF =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpxorq dst s1 rm)
        | 1, 1, true, 0xDB =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpandq dst s1 rm)
        | 1, 1, true, 0xEB =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vporq dst s1 rm)
        | 1, 1, true, 0x73 =>
            if !e.rp && !e.r then
              let dst ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
              let imm ← Decode.byte
              match regLow with
              | 6 => pure (.vpsllqImm dst rm imm)
              | 2 => pure (.vpsrlqImm dst rm imm)
              | _ => Decode.fail
            else Decode.fail
        | 1, 1, true, 0x72 =>
            if !e.rp && !e.r && regLow == 0 then
              let dst ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
              let imm ← Decode.byte
              pure (.vprorqImm dst rm imm)
            else Decode.fail
        | 1, 1, false, 0x72 =>
            if !e.rp && !e.r then
              let dst ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
              let imm ← Decode.byte
              match regLow with
              | 6 => pure (.vpslldImm dst rm imm)
              | 2 => pure (.vpsrldImm dst rm imm)
              | _ => Decode.fail
            else Decode.fail
        | 2, 1, false, 0x00 =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpshufb dst s1 rm)
        | 2, 1, true, 0x59 =>
            if !e.vp && e.vvvv == 0 then
              let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
              pure (.vpbroadcastqRR dst rm)
            else Decode.fail
        | 2, 1, false, 0x58 =>
            if !e.vp && e.vvvv == 0 then
              let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
              pure (.vpbroadcastdRR dst rm)
            else Decode.fail
        | 2, 1, false, 0x78 =>
            if !e.vp && e.vvvv == 0 then
              let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
              pure (.vpbroadcastbRR dst rm)
            else Decode.fail
        | 2, 1, false, 0xDC =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vaesenc dst s1 rm)
        | 3, 1, false, 0x44 =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            let imm ← Decode.byte
            pure (.vpclmulqdq dst s1 rm imm)
        | 2, 1, true, 0x40 =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpmullq dst s1 rm)
        | 2, 1, false, 0x8D =>
            let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
            let idx ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
            pure (.vpermb dst idx rm)
        | _, _, _, _ => Decode.fail
      else
        if e.vp || e.vvvv != 0 then Decode.fail
        let reg ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        match e.map, e.pp, e.w, op.toNat with
        | 1, 2, true, 0x6F =>
            let addr ← decodeEvexMemory 64 e.x e.b modrm
            pure (.vmovdqu64Load reg addr)
        | 1, 2, true, 0x7F =>
            let addr ← decodeEvexMemory 64 e.x e.b modrm
            pure (.vmovdqu64Store addr reg)
        | 1, 1, true, 0x6F =>
            let addr ← decodeEvexMemory 64 e.x e.b modrm
            pure (.vmovdqa64Load reg addr)
        | 1, 1, true, 0x7F =>
            let addr ← decodeEvexMemory 64 e.x e.b modrm
            pure (.vmovdqa64Store addr reg)
        | 2, 1, true, 0x59 =>
            let addr ← decodeEvexMemory 8 e.x e.b modrm
            pure (.vpbroadcastqMem reg addr)
        | 2, 1, false, 0x58 =>
            let addr ← decodeEvexMemory 4 e.x e.b modrm
            pure (.vpbroadcastdMem reg addr)
        | 2, 1, false, 0x78 =>
            let addr ← decodeEvexMemory 1 e.x e.b modrm
            pure (.vpbroadcastbMem reg addr)
        | _, _, _, _ => Decode.fail) : Decode.Parser Avx512Instr) bytes

/-! ## `ByteArray`-Level Decoder & `ByteEval`-Style Runner -/

structure Decoded512 where
  instr : Avx512Instr
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def decodeAt (text : ByteArray) (offset : Nat) : Option Decoded512 := do
  if offset ≤ text.size then
    let tail := (text.extract offset text.size).toList
    let (instr, rest) ← decode tail
    pure { instr, length := tail.length - rest.length }
  else
    none

def Avx512State.step (text : ByteArray) (textBase : Word) (st : Avx512State) :
    Except Avx512Fault Avx512State := do
  let offset := (st.rip - textBase).toNat
  match decodeAt text offset with
  | none => .error (.decode st.rip)
  | some d =>
      let st' ← Avx512State.execInstr d.instr st
      pure { st' with rip := st.rip + UInt64.ofNat d.length }

def Avx512State.run (text : ByteArray) (textBase : Word) :
    Nat → Avx512State → Except Avx512Fault Avx512State
  | 0, st => .ok st
  | fuel + 1, st => do
      let st' ← Avx512State.step text textBase st
      Avx512State.run text textBase fuel st'

end IxCC.X86.Avx2.Avx512
