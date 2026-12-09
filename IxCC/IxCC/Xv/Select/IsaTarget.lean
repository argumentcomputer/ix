import IxCC.Xv.Syntax
import IxCC.X86.Basic

/-!
# Target ISA gating for instruction selection (`Xv.Select.IsaTarget`)

Explicit hardware ISA profile selecting between:
- **`IsaTarget.base`**: portable x86-64-v1 + SSE2 baseline (`X86.Op.isBase = true`),
  guaranteed on every 64-bit x86 processor and compatible with strict `Ring0`
  portable baseline admission (`mul r/m64` for 64×64→128 widening multiply).
- **`IsaTarget.v3`**: x86-64-v3 with BMI2 (`mulx`/`rorx`/`shlx`/`shrx`/`sarx`)
  and ADX (`adcx`/`adox`), enabling non-destructive flag-free `mulxVRM`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select

open IxCC.Lir (VReg)
open IxCC.Xv

/-- Target x86-64 hardware ISA profile for instruction selection. -/
inductive IsaTarget where
  /-- Portable x86-64-v1 + SSE2 baseline (`X86.Op.isBase = true`). -/
  | base
  /-- x86-64-v3 with BMI2 and ADX extensions. -/
  | v3
  deriving DecidableEq, BEq, Repr, Inhabited

namespace IsaTarget

/-- Whether `t` enables BMI2 instructions (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`). -/
def allowsBmi2 : IsaTarget → Bool
  | .base => false
  | .v3 => true

/-- Whether `t` enables ADX instructions (`adcx`, `adox`). -/
def allowsAdx : IsaTarget → Bool
  | .base => false
  | .v3 => true

/-- Whether `t` admits table rows requiring hardware tier `tier`. -/
def allowsTier : IsaTarget → X86.IsaTier → Bool
  | .base, .base => true
  | .base, _ => false
  | .v3, .base => true
  | .v3, .ssse3 => true
  | .v3, .sse42 => true
  | .v3, .abm => true
  | .v3, .bmi1 => true
  | .v3, .bmi2 => true
  | .v3, .adx => true
  | .v3, .aesni => false
  | .v3, .pclmulqdq => false
  | .v3, .avx2 => false

/-- Whether `t` admits x86 table row `o`. -/
def allowsOp (t : IsaTarget) (o : X86.Op) : Bool :=
  t.allowsTier o.isaTier

/-- Widening 64×64→128 unsigned multiply row for `t`:
BMI2 `mulx r64, r64, r/m64` on `.v3`, portable x86-64-v1 `mul r/m64` on `.base`. -/
def mulWideOp (t : IsaTarget) : X86.Op :=
  if t.allowsBmi2 then X86.Op.mulxVRM .w64 else X86.Op.mulM .w64

theorem allowsOp_base_eq_isBase (o : X86.Op) :
    IsaTarget.base.allowsOp o = o.isBase := by
  simp only [allowsOp, X86.Op.isBase]
  cases o.isaTier <;> rfl

theorem mulWideOp_base : IsaTarget.base.mulWideOp = X86.Op.mulM .w64 := rfl

theorem mulWideOp_v3 : IsaTarget.v3.mulWideOp = X86.Op.mulxVRM .w64 := rfl

theorem mulWideOp_base_isBase : IsaTarget.base.mulWideOp.isBase = true := rfl

theorem mulWideOp_allows (t : IsaTarget) : t.allowsOp t.mulWideOp = true := by
  cases t <;> rfl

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

/-- Whether every `X86.Op` inside an Xv instruction is admitted by `t`. -/
def instAllowsIsa (t : IsaTarget) : Inst VReg → Bool
  | .op o _ _ => t.allowsOp o
  | .fused p _ c _ _ => t.allowsOp p && t.allowsOp c
  | .chain parts => parts.all fun part => t.allowsOp part.1
  | .move _ _ | .zero _ | .vec16 .. | .vec _ | .call .. => true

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
