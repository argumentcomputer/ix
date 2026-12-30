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

/-- Canonical 1-byte wire tag for `IsaTarget` (used by Mode `0x04` `.ix.cert` trailers). -/
def toUInt8 : IsaTarget → UInt8
  | .base => 0x00
  | .modern => 0x01
  | .avx512 => 0x02

/-- Canonical decoder for a 1-byte `IsaTarget` wire tag (rejects all values `≥ 0x03`). -/
def ofUInt8? : UInt8 → Option IsaTarget
  | 0x00 => some .base
  | 0x01 => some .modern
  | 0x02 => some .avx512
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (t : IsaTarget) : ofUInt8? t.toUInt8 = some t := by
  cases t <;> rfl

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

/-- Whether `t` admits table rows requiring hardware tier `tier`.
`.base` admits only `.base`; `.modern` admits `.base` through `.avx2` (rejecting all AVX-512,
`gfni`, `vaes`, `vpclmulqdq`, and `shani` tiers); `.avx512` admits all modeled tiers. -/
def allowsTier : IsaTarget → X86.IsaTier → Bool
  | .base, .base => true
  | .base, _ => false
  | .modern, .base | .modern, .ssse3 | .modern, .sse42 | .modern, .aesni
  | .modern, .pclmulqdq | .modern, .abm | .modern, .bmi1 | .modern, .bmi2
  | .modern, .adx | .modern, .avx2 => true
  | .modern, _ => false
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

/-- Bitmask for each modeled `X86.IsaTier` in a 32-bit feature set. -/
def tierBit : X86.IsaTier → UInt32
  | .base => 0
  | .ssse3 => 0x00000001
  | .sse42 => 0x00000002
  | .aesni => 0x00000004
  | .pclmulqdq => 0x00000008
  | .abm => 0x00000010
  | .bmi1 => 0x00000020
  | .bmi2 => 0x00000040
  | .adx => 0x00000080
  | .avx2 => 0x00000100
  | .avx512f => 0x00000200
  | .avx512cd => 0x00000400
  | .avx512bw => 0x00000800
  | .avx512dq => 0x00001000
  | .avx512vl => 0x00002000
  | .avx512vbmi => 0x00004000
  | .avx512vbmi2 => 0x00008000
  | .avx512bitalg => 0x00010000
  | .avx512vpopcntdq => 0x00020000
  | .avx512vnni => 0x00040000
  | .avx512ifma => 0x00080000
  | .gfni => 0x00100000
  | .vaes => 0x00200000
  | .vpclmulqdq => 0x00400000
  | .shani => 0x00800000

/-- Complete bitmask of all non-base hardware features admitted by `t`. -/
def featureMask : IsaTarget → UInt32
  | .base => 0x00000000
  | .modern => 0x000001FF
  | .avx512 => 0x00FFFFFF

/-- Whether every bit set in `mask` is admitted by profile `t` (no unmodeled or higher-tier bits). -/
def allowsFeatures (t : IsaTarget) (mask : UInt32) : Bool :=
  (mask &&& ~~~t.featureMask) == 0

theorem allowsTier_iff_allowsFeatures (t : IsaTarget) (k : X86.IsaTier) :
    t.allowsTier k = t.allowsFeatures (tierBit k) := by
  cases t <;> cases k <;> decide

theorem allowsFeatures_zero (t : IsaTarget) : t.allowsFeatures 0 = true := by
  cases t <;> decide

theorem allowsFeatures_or {t : IsaTarget} {a b : UInt32} :
    t.allowsFeatures (a ||| b) = (t.allowsFeatures a && t.allowsFeatures b) := by
  unfold allowsFeatures
  have hiff : ((a ||| b) &&& ~~~t.featureMask) = 0 ↔
      (a &&& ~~~t.featureMask) = 0 ∧ (b &&& ~~~t.featureMask) = 0 := by
    constructor
    · intro h
      have hbit : ∀ i, i < 32 →
          (((a &&& ~~~t.featureMask).toBitVec.getLsbD i = false) ∧
           ((b &&& ~~~t.featureMask).toBitVec.getLsbD i = false)) := by
        intro i _
        have hi := congrArg (fun x => x.toBitVec.getLsbD i) h
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
        rcases Bool.and_eq_false_iff.mp hi with ho | hm
        · obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp ho
          simp [ha, hb]
        · constructor <;> rw [hm] <;> simp
      exact ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
               simpa using (hbit i hi).1),
             UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
               simpa using (hbit i hi).2)⟩
    · rintro ⟨ha, hb⟩
      apply UInt32.eq_of_toBitVec_eq
      rw [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right,
        ← UInt32.toBitVec_and, ← UInt32.toBitVec_and, ha, hb]
      simp
  cases h1 : (a &&& ~~~t.featureMask == 0) <;> cases h2 : (b &&& ~~~t.featureMask == 0)
  · simp only [Bool.false_and]
    exact beq_false_of_ne (fun h => by
      have ha := (hiff.mp h).1
      rw [beq_iff_eq.mpr ha] at h1; cases h1)
  · simp only [Bool.false_and]
    exact beq_false_of_ne (fun h => by
      have ha := (hiff.mp h).1
      rw [beq_iff_eq.mpr ha] at h1; cases h1)
  · simp only [Bool.true_and]
    exact beq_false_of_ne (fun h => by
      have hb := (hiff.mp h).2
      rw [beq_iff_eq.mpr hb] at h2; cases h2)
  · simp only [Bool.true_and]
    exact beq_iff_eq.mpr (hiff.mpr ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)

theorem modern_rejects_avx512f : IsaTarget.modern.allowsTier .avx512f = false := rfl
theorem modern_rejects_vaes : IsaTarget.modern.allowsTier .vaes = false := rfl
theorem modern_rejects_vpclmulqdq : IsaTarget.modern.allowsTier .vpclmulqdq = false := rfl
theorem modern_rejects_gfni : IsaTarget.modern.allowsTier .gfni = false := rfl
theorem modern_rejects_shani : IsaTarget.modern.allowsTier .shani = false := rfl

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
  | .externBlob blob => bodyBits ||| blob.featureMask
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
    | .externBlob blob => t.allowsFeatures blob.featureMask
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
  | .move _ _ | .zero _ | .vec16 .. | .call .. | .externCall .. => true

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
