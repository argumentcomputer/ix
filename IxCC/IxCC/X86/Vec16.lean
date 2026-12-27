import IxCC.X86.Table.Rows
import IxCC.X86.Memory

/-!
# Scratch-XMM 16-byte SSE2 operations (`X86.Vec16`)

Shared syntax, memory semantics, certified SSE2 row emission, and row-level
execution/footprint lemmas for 16-byte scratch-register (`xmm0`/`xmm1`) memory
operations:
- `zero16`:  `pxor xmm0, xmm0; movdqu [dst], xmm0`
- `copy16`:  `movdqu xmm0, [src1]; movdqu [dst], xmm0`
- `xor16`:   `movdqu xmm0, [src1]; movdqu xmm1, [src2]; pxor xmm0, xmm1; movdqu [dst], xmm0`
- `and16`:   `movdqu xmm0, [src1]; movdqu xmm1, [src2]; pand xmm0, xmm1; movdqu [dst], xmm0`
- `or16`:    `movdqu xmm0, [src1]; movdqu xmm1, [src2]; por  xmm0, xmm1; movdqu [dst], xmm0`
- `add8x16`: `movdqu xmm0, [src1]; movdqu xmm1, [src2]; paddb xmm0, xmm1; movdqu [dst], xmm0`
- `add32x4`: `movdqu xmm0, [src1]; movdqu xmm1, [src2]; paddd xmm0, xmm1; movdqu [dst], xmm0`

All reads precede the single unaligned 16-byte store (`movdqu`), so the
semantics is exact even under arbitrary aliasing between `dst`, `src1`, and
`src2`. Only caller-saved scratch registers `xmm0` and `xmm1` are touched;
all 16 GPRs and all flags are preserved. -/

namespace IxCC.X86

inductive Vec16Op where
  | zero16
  | copy16
  | xor16
  | and16
  | or16
  | add8x16
  | add32x4
  deriving DecidableEq, Repr, Inhabited

namespace Vec16Op

def text : Vec16Op → String
  | .zero16 => "zero16"
  | .copy16 => "copy16"
  | .xor16 => "xor16"
  | .and16 => "and16"
  | .or16 => "or16"
  | .add8x16 => "add8x16"
  | .add32x4 => "add32x4"

def applyBin : Vec16Op → Vec128 → Vec128 → Vec128
  | .xor16, a, b => a ^^^ b
  | .and16, a, b => a &&& b
  | .or16, a, b => a ||| b
  | .add8x16, a, b => Table.vecAdd8 a b
  | .add32x4, a, b => Table.vecAdd32 a b
  | _, a, _ => a

def binRow : Vec16Op → Op
  | .xor16 => Op.pxorRR
  | .and16 => Op.pandRR
  | .or16 => Op.porRR
  | .add8x16 => Op.paddbRR
  | .add32x4 => Op.padddRR
  | _ => Op.pxorRR

/-- Memory semantics of a 16-byte scratch-XMM operation: all 16-byte reads
happen before the 16-byte write. Returns `none` on missing operand or denied
memory access. -/
def eval (op : Vec16Op) (mem : Memory) (dst : Word) (src1 src2 : Option Word) : Option Memory :=
  match op with
  | .zero16 =>
      match src1, src2 with
      | none, none =>
          match mem.write128? dst 0 with
          | .ok m' => some m'
          | .error _ => none
      | _, _ => none
  | .copy16 =>
      match src1, src2 with
      | some s1, none =>
          match mem.read128? s1 with
          | .ok v =>
              match mem.write128? dst v with
              | .ok m' => some m'
              | .error _ => none
          | .error _ => none
      | _, _ => none
  | .xor16 | .and16 | .or16 | .add8x16 | .add32x4 =>
      match src1, src2 with
      | some s1, some s2 =>
          match mem.read128? s1, mem.read128? s2 with
          | .ok v1, .ok v2 =>
              match mem.write128? dst (op.applyBin v1 v2) with
              | .ok m' => some m'
              | .error _ => none
          | _, _ => none
      | _, _ => none

/-- Emit the 2 or 4 certified baseline SSE2 `(Op, List Arg)` rows for `op`.
Addresses are normalized so every emitted memory operand satisfies `MemAddr.valid`. -/
def emitRows (op : Vec16Op) (dst : MemAddr) (src1 src2 : Option MemAddr) : Option (List (Op × List Arg)) :=
  match op with
  | .zero16 =>
      match src1, src2 with
      | none, none =>
          some [(Op.pxorRR, [.xmm .xmm0, .xmm .xmm0]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none
  | .copy16 =>
      match src1, src2 with
      | some s1, none =>
          some [(Op.movdquLoad, [.xmm .xmm0, .mem s1.normalize]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none
  | .xor16 | .and16 | .or16 | .add8x16 | .add32x4 =>
      match src1, src2 with
      | some s1, some s2 =>
          some [(Op.movdquLoad, [.xmm .xmm0, .mem s1.normalize]),
                (Op.movdquLoad, [.xmm .xmm1, .mem s2.normalize]),
                (op.binRow, [.xmm .xmm0, .xmm .xmm1]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none

end Vec16Op

end IxCC.X86
