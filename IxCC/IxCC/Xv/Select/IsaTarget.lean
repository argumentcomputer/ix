import IxCC.Xv.Syntax
import IxCC.X86.Basic

/-!
# Target ISA profiles for instruction selection (`Xv.Select.IsaTarget`)

Explicit hardware-aligned x86-64 profiles:
- **`IsaTarget.base`** (`x86_64-base`): portable x86-64 + SSE2 baseline (`X86.Op.isBase = true`),
  guaranteed on every 64-bit x86 processor and compatible with strict `Ring0` portable baseline
  admission (`mul r/m64` for 64×64→128 widening multiply).
- **`IsaTarget.modern`** (`x86_64-modern`): modern desktop/cloud baseline (Broadwell 2014+ /
  Zen 1 2017+): SSSE3, SSE4.2/POPCNT, ABM/LZCNT, BMI1, BMI2 (`mulx`/`rorx`/`shlx`/`shrx`/`sarx`),
  ADX (`adcx`/`adox`), AVX2, AES-NI, and PCLMULQDQ.
- **`IsaTarget.avx512`** (`x86_64-avx512`): server/prover AVX-512 profile (Ice Lake /
  Sapphire Rapids / Zen 4+): `modern` plus AVX-512{F,CD,BW,DQ,VL}, VBMI, VBMI2, BITALG,
  VPOPCNTDQ, VNNI, IFMA, GFNI, VAES, VPCLMULQDQ, and SHA-NI.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select

open IxCC.Lir (VReg)
open IxCC.Xv

/-- Target x86-64 hardware ISA profile for instruction selection and verification. -/
inductive IsaTarget where
  /-- Portable x86-64 + SSE2 baseline (`x86_64-base`, `X86.Op.isBase = true`). -/
  | base
  /-- Modern x86-64 desktop/cloud baseline (`x86_64-modern`: Broadwell+ / Zen 1+). -/
  | modern
  /-- Modern AVX-512 server/prover profile (`x86_64-avx512`: Ice Lake+ / Zen 4+). -/
  | avx512
  deriving DecidableEq, BEq, Repr, Inhabited

namespace IsaTarget

/-- Canonical published profile name. -/
def name : IsaTarget → String
  | .base => "x86_64-base"
  | .modern => "x86_64-modern"
  | .avx512 => "x86_64-avx512"

/-- Whether `t` enables BMI2 instructions (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`). -/
def allowsBmi2 : IsaTarget → Bool
  | .base => false
  | .modern | .avx512 => true

/-- Whether `t` enables ADX instructions (`adcx`, `adox`). -/
def allowsAdx : IsaTarget → Bool
  | .base => false
  | .modern | .avx512 => true

/-- Whether `t` enables AES-NI 128-bit cryptographic instructions. -/
def allowsAesNi : IsaTarget → Bool
  | .base => false
  | .modern | .avx512 => true

/-- Whether `t` enables carry-less multiplication (`pclmulqdq`). -/
def allowsPclmulqdq : IsaTarget → Bool
  | .base => false
  | .modern | .avx512 => true

/-- Whether `t` enables 256-bit AVX2 vector instructions. -/
def allowsAvx2 : IsaTarget → Bool
  | .base => false
  | .modern | .avx512 => true

/-- Whether `t` enables modern AVX-512 extensions (Ice Lake+ / Zen 4+). -/
def allowsAvx512 : IsaTarget → Bool
  | .base | .modern => false
  | .avx512 => true

/-- Whether `t` enables SHA-NI instructions. -/
def allowsShaNi : IsaTarget → Bool
  | .base | .modern => false
  | .avx512 => true

/-- Whether `t` admits table rows requiring hardware tier `tier`. -/
def allowsTier : IsaTarget → X86.IsaTier → Bool
  | .base, .base => true
  | .base, _ => false
  | .modern, _ => true
  | .avx512, _ => true

/-- Whether `t` admits x86 table row `o`. -/
def allowsOp (t : IsaTarget) (o : X86.Op) : Bool :=
  t.allowsTier o.isaTier

/-- Widening 64×64→128 unsigned multiply row for `t`:
BMI2 `mulx r64, r64, r/m64` on `.modern`/`.avx512`, portable `mul r/m64` on `.base`. -/
def mulWideOp (t : IsaTarget) : X86.Op :=
  if t.allowsBmi2 then X86.Op.mulxVRM .w64 else X86.Op.mulM .w64

theorem allowsOp_base_eq_isBase (o : X86.Op) :
    IsaTarget.base.allowsOp o = o.isBase := by
  simp only [allowsOp, X86.Op.isBase]
  cases o.isaTier <;> rfl

theorem mulWideOp_base : IsaTarget.base.mulWideOp = X86.Op.mulM .w64 := rfl

theorem mulWideOp_modern : IsaTarget.modern.mulWideOp = X86.Op.mulxVRM .w64 := rfl

theorem mulWideOp_avx512 : IsaTarget.avx512.mulWideOp = X86.Op.mulxVRM .w64 := rfl

theorem mulWideOp_base_isBase : IsaTarget.base.mulWideOp.isBase = true := rfl

theorem mulWideOp_allows (t : IsaTarget) : t.allowsOp t.mulWideOp = true := by
  cases t <;> rfl

/-- Bitmask for each modeled `X86.IsaTier` in a feature set. -/
def tierBit : X86.IsaTier → UInt32
  | .base => 0
  | .ssse3 => 0x001
  | .sse42 => 0x002
  | .aesni => 0x004
  | .pclmulqdq => 0x008
  | .abm => 0x010
  | .bmi1 => 0x020
  | .bmi2 => 0x040
  | .adx => 0x080
  | .avx2 => 0x100

/-- Exact bitmask of non-base hardware extensions used by an `X86.Instr`. -/
def instrFeatures : X86.Instr → UInt32
  | .op o _ => tierBit o.isaTier
  | .fused p _ c _ => tierBit p.isaTier ||| tierBit c.isaTier
  | .chain first rest => rest.foldl (fun acc r => acc ||| tierBit r.1.isaTier) (tierBit first.1.isaTier)
  | .call _ | .callRuntime _ | .unwind _ => 0

/-- Exact bitmask of non-base hardware extensions used by an `X86.Block`. -/
def blockFeatures (b : X86.Block) : UInt32 :=
  let bodyBits := b.instructions.toList.foldl (fun acc i => acc ||| instrFeatures i) 0
  match b.terminator with
  | .branch p .. => bodyBits ||| tierBit p.isaTier
  | _ => bodyBits

/-- Exact bitmask of non-base hardware extensions used by an `X86.Program`. -/
def programFeatures (p : X86.Program) : UInt32 :=
  p.blocks.toList.foldl (fun acc b => acc ||| blockFeatures b) 0

/-! ### Admission of a typed x86 program

The checker's gate on what a replay laid out: every table row of the typed
program is admitted by the target, including the rows `vec`/`vec16` lower to
and the flag producer of each branch. -/

/-- Whether every row of a typed x86 instruction is admitted by `t`. -/
def instrAllows (t : IsaTarget) : X86.Instr → Bool
  | .op o _ => t.allowsOp o
  | .fused p _ c _ => t.allowsOp p && t.allowsOp c
  | .chain first rest => t.allowsOp first.1 && rest.all fun r => t.allowsOp r.1
  | .call _ | .callRuntime _ | .unwind _ => true

/-- Whether every row of a typed x86 block, its branch's flag producer
included, is admitted by `t`. -/
def blockAllows (t : IsaTarget) (b : X86.Block) : Bool :=
  b.instructions.toList.all t.instrAllows &&
    match b.terminator with
    | .branch p .. => t.allowsOp p
    | _ => true

/-- Whether every row of a typed x86 program is admitted by `t`. -/
def programAllows (t : IsaTarget) (p : X86.Program) : Bool :=
  p.blocks.toList.all t.blockAllows

end IsaTarget

/-- The checker's admission of a typed x86 program for an optional target: no
constraint when none is named. -/
def programAllowsIsa : Option IsaTarget → X86.Program → Bool
  | none, _ => true
  | some t, p => t.programAllows p

/-- Whether a 128-bit register vector instruction is admitted by `t`. -/
def vecInstAllowsIsa (t : IsaTarget) : VecInst VReg → Bool
  | .vbin .pshufb _ _ => t.allowsTier .ssse3
  | _ => true

/-- Whether every `X86.Op` inside an Xv instruction is admitted by `t`. -/
def instAllowsIsa (t : IsaTarget) : Inst VReg → Bool
  | .op o _ _ => t.allowsOp o
  | .fused p _ c _ _ => t.allowsOp p && t.allowsOp c
  | .chain parts => parts.all fun part => t.allowsOp part.1
  | .vec v => vecInstAllowsIsa t v
  | .move _ _ | .zero _ | .vec16 .. | .call .. => true

/-- Whether every `X86.Op` inside an Xv terminator is admitted by `t`. -/
def termAllowsIsa (t : IsaTarget) : Term VReg → Bool
  | .jcc p _ _ _ _ _ => t.allowsOp p
  | .jmp _ | .ret _ | .tail .. | .fail _ | .trap => true

/-- Whether every `X86.Op` inside an Xv block is admitted by `t`. -/
def blockAllowsIsa (t : IsaTarget) (b : Block VReg) : Bool :=
  b.body.toList.all (instAllowsIsa t) && termAllowsIsa t b.term

/-- Whether every `X86.Op` inside an Xv function is admitted by `t`. -/
def funcAllowsIsa (t : IsaTarget) (f : Func VReg) : Bool :=
  f.blocks.toList.all (blockAllowsIsa t)

/-- Whether every `X86.Op` inside an Xv program is admitted by `t`. -/
def progAllowsIsa (t : IsaTarget) (p : VProgram) : Bool :=
  p.funcs.toList.all (funcAllowsIsa t)

/-- Demote a well-formed BMI2 `mulxVRM .w64` widening multiply instruction to
portable x86-64-v1 `mulM .w64` with the exact same virtual operands. -/
def demoteMulxInst : Inst VReg → Inst VReg
  | .op o [lo, hi] [factor, .r a] =>
      if o == X86.Op.mulxVRM .w64 && match factor with | .i _ => false | _ => true then
        .op (X86.Op.mulM .w64) [lo, hi] [factor, .r a]
      else
        .op o [lo, hi] [factor, .r a]
  | i => i

def demoteMulxBlock (b : Block VReg) : Block VReg :=
  { b with body := b.body.map demoteMulxInst }

def demoteMulxFunc (f : Func VReg) : Func VReg :=
  { f with blocks := f.blocks.map demoteMulxBlock }

def demoteMulxProgram (p : VProgram) : VProgram :=
  { p with funcs := p.funcs.map demoteMulxFunc }

end IxCC.Xv.Select
