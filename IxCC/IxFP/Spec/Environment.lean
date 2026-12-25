/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
Environment / MXCSR model adapted from lean-ieee754 (Apache-2.0) directly onto IxFP.Spec.
-/

import IxFP.Spec.IEEE.Policy
import IxFP.Spec.X86.Policy

/-!
# IEEE-754 Execution Environment and MXCSR Control Word

Defines the `Init`-only `Environment` (rounding mode, FTZ, DAZ, exception
masks, sticky `Flags`), the canonical deterministic `MXCSR = 0x1F80` constant,
and lossless `ofMxcsr` / `toMxcsr` encoding on the low 16 bits of `MXCSR`.
-/

namespace IxFP
namespace Spec

open IEEEFloat

/-- Canonical deterministic x86-64 `MXCSR` value:
RNE (`RC = 00`), all 6 exception masks set (`0x1F80`), `FTZ = 0`, `DAZ = 0`,
no sticky flags raised. -/
def mxcsrDefault : UInt32 := 0x1F80

/-- Floating-point execution environment mirroring x86-64 `MXCSR`. -/
structure Environment where
  rm : RoundingMode := .nearestEven
  ftz : Bool := false
  daz : Bool := false
  invalidMask : Bool := true
  denormalMask : Bool := true
  divByZeroMask : Bool := true
  overflowMask : Bool := true
  underflowMask : Bool := true
  precisionMask : Bool := true
  flags : Flags := {}
  deriving DecidableEq, Repr, Inhabited

namespace Environment

/-- The canonical deterministic `IxFP` environment (`MXCSR = 0x1F80`). -/
def x86Default : Environment := {}

/-- Encode IEEE rounding mode to `MXCSR.RC` bits `[14:13]`. -/
def rcBits : RoundingMode → UInt32
  | .nearestEven => 0
  | .down => 1
  | .up => 2
  | .towardZero => 3
  | .nearestAway => 0
  | .odd => 0

/-- Decode `MXCSR.RC` bits `[14:13]` to IEEE rounding mode. -/
def rmOfRc (rc : UInt32) : RoundingMode :=
  match rc &&& 3 with
  | 0 => .nearestEven
  | 1 => .down
  | 2 => .up
  | _ => .towardZero

private def bitIf (b : Bool) (shift : UInt32) : UInt32 :=
  if b then (1 : UInt32) <<< shift else 0

private def testBit (w : UInt32) (shift : UInt32) : Bool :=
  ((w >>> shift) &&& 1) != 0

/-- Encode an `Environment` to the 16-bit architectural `MXCSR` word. -/
def toMxcsr (env : Environment) : UInt32 :=
  bitIf env.flags.invalid 0 |||
  bitIf env.flags.denormal 1 |||
  bitIf env.flags.divByZero 2 |||
  bitIf env.flags.overflow 3 |||
  bitIf env.flags.underflow 4 |||
  bitIf env.flags.precision 5 |||
  bitIf env.daz 6 |||
  bitIf env.invalidMask 7 |||
  bitIf env.denormalMask 8 |||
  bitIf env.divByZeroMask 9 |||
  bitIf env.overflowMask 10 |||
  bitIf env.underflowMask 11 |||
  bitIf env.precisionMask 12 |||
  (rcBits env.rm <<< 13) |||
  bitIf env.ftz 15

/-- Decode an `MXCSR` word to an `Environment`. -/
def ofMxcsr (w : UInt32) : Environment where
  rm := rmOfRc (w >>> 13)
  ftz := testBit w 15
  daz := testBit w 6
  invalidMask := testBit w 7
  denormalMask := testBit w 8
  divByZeroMask := testBit w 9
  overflowMask := testBit w 10
  underflowMask := testBit w 11
  precisionMask := testBit w 12
  flags :=
    { invalid := testBit w 0
      denormal := testBit w 1
      divByZero := testBit w 2
      overflow := testBit w 3
      underflow := testBit w 4
      precision := testBit w 5 }

/-- `x86Default.toMxcsr = 0x1F80`. -/
theorem toMxcsr_x86Default : x86Default.toMxcsr = mxcsrDefault := by decide

/-- `ofMxcsr 0x1F80 = x86Default`. -/
theorem ofMxcsr_default : ofMxcsr mxcsrDefault = x86Default := by decide

/-- True iff `env` is in the canonical deterministic configuration (ignoring sticky flags). -/
def isDeterministic (env : Environment) : Bool :=
  env.rm == .nearestEven && !env.ftz && !env.daz &&
  env.invalidMask && env.denormalMask && env.divByZeroMask &&
  env.overflowMask && env.underflowMask && env.precisionMask

theorem isDeterministic_x86Default : x86Default.isDeterministic = true := by decide

/-- Merge raised operation flags into the sticky environment flags. -/
def record (env : Environment) (fl : Flags) : Environment :=
  { env with flags := env.flags ||| fl }

/-- Clear all sticky exception flags. -/
def clearFlags (env : Environment) : Environment :=
  { env with flags := {} }

theorem record_preserves_isDeterministic (env : Environment) (fl : Flags) :
    (env.record fl).isDeterministic = env.isDeterministic := rfl

theorem clearFlags_preserves_isDeterministic (env : Environment) :
    env.clearFlags.isDeterministic = env.isDeterministic := rfl

theorem record_assoc (env : Environment) (f1 f2 : Flags) :
    (env.record f1).record f2 = env.record (f1 ||| f2) := by
  unfold record
  cases env with | mk rm ftz daz im dm zm om um pm fl =>
  cases fl; cases f1; cases f2
  dsimp only [HOr.hOr, OrOp.or]
  congr 1; simp [Bool.or_assoc]

/-- Execute a stateful operation, returning its result and updated environment. -/
def runOp {α : Type} (env : Environment) (r : α × Flags) : α × Environment :=
  (r.1, env.record r.2)

private theorem testBit_toMxcsr_bitIf (b : Bool) (s k : UInt32) (hs : s.toNat < 16) (hk : k.toNat < 16) :
    ((bitIf b s >>> k) &&& 1 != 0) = (b && (s == k)) := by
  have haux : ∀ (b' : Bool) (s' k' : Fin 16),
      ((bitIf b' s'.val.toUInt32 >>> k'.val.toUInt32) &&& 1 != 0) = (b' && (s' == k')) := by
    decide
  have hse : s.toNat.toUInt32 = s := by
    apply UInt32.toNat_inj.mp
    simp [Nat.toUInt32]
  have hke : k.toNat.toUInt32 = k := by
    apply UInt32.toNat_inj.mp
    simp [Nat.toUInt32]
  have := haux b ⟨s.toNat, hs⟩ ⟨k.toNat, hk⟩
  rw [hse, hke] at this
  have heq : (⟨s.toNat, hs⟩ == (⟨k.toNat, hk⟩ : Fin 16)) = (s == k) := by
    cases h : s == k
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro he; apply h
      exact UInt32.toNat_inj.mp (Fin.mk.inj he)
    · simp only [beq_iff_eq] at h ⊢
      exact Fin.ext (congrArg UInt32.toNat h)
  rw [this, heq]

private theorem nat_testBit_eq_shr_and (n k : Nat) :
    ((n >>> k) &&& 1 != 0) = n.testBit k := by
  rw [Nat.testBit, Nat.and_comm 1 (n >>> k)]

private theorem uint32_testBit_eq (x k : UInt32) (hk : k.toNat < 32) :
    ((x >>> k &&& 1) != 0) = x.toNat.testBit k.toNat := by
  have h1 : (x >>> k &&& 1 != 0) = ((x >>> k &&& 1).toNat != 0) := by
    cases h : (x >>> k &&& 1) == 0
    · have hne : (x >>> k &&& 1).toNat ≠ 0 := by
        intro hz
        have : (x >>> k &&& 1) = 0 := UInt32.toNat_inj.mp hz
        rw [this] at h; cases h
      simp [bne, h]
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
        Nat.and_one_is_mod] at hne
      omega
    · have hz : (x >>> k &&& 1).toNat = 0 := congrArg UInt32.toNat (eq_of_beq h)
      simp [bne, h, hz]
  rw [h1, UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
    show (1 : UInt32).toNat = 1 from rfl, nat_testBit_eq_shr_and]

private theorem testBit_or_eq (a b k : UInt32) (hk : k.toNat < 32) :
    testBit (a ||| b) k = (testBit a k || testBit b k) := by
  unfold testBit
  rw [uint32_testBit_eq (a ||| b) k hk, uint32_testBit_eq a k hk, uint32_testBit_eq b k hk,
    UInt32.toNat_or, Nat.testBit_or]

private theorem testBit_toMxcsr_of_lt16 (env : Environment) (k : UInt32) (hk : k.toNat < 16) :
    testBit env.toMxcsr k =
      match k.toNat with
      | 0 => env.flags.invalid
      | 1 => env.flags.denormal
      | 2 => env.flags.divByZero
      | 3 => env.flags.overflow
      | 4 => env.flags.underflow
      | 5 => env.flags.precision
      | 6 => env.daz
      | 7 => env.invalidMask
      | 8 => env.denormalMask
      | 9 => env.divByZeroMask
      | 10 => env.overflowMask
      | 11 => env.underflowMask
      | 12 => env.precisionMask
      | 13 => ((rcBits env.rm &&& 1) != 0)
      | 14 => (((rcBits env.rm >>> 1) &&& 1) != 0)
      | _ => env.ftz := by
  have hk32 : k.toNat < 32 := by omega
  unfold toMxcsr
  repeat rw [testBit_or_eq _ _ k hk32]
  have hb : ∀ (b : Bool) (s : UInt32), s.toNat < 16 → testBit (bitIf b s) k = (b && (s == k)) := by
    intro b s hs; unfold testBit; exact testBit_toMxcsr_bitIf b s k hs hk
  have hrc : testBit (rcBits env.rm <<< 13) k =
      (if k.toNat = 13 then (rcBits env.rm &&& 1 != 0)
       else if k.toNat = 14 then ((rcBits env.rm >>> 1) &&& 1 != 0)
       else false) := by
    have hfin : ∀ (rc : Fin 4) (kf : Fin 16),
        testBit (rc.val.toUInt32 <<< 13) kf.val.toUInt32 =
          (if kf.val = 13 then (rc.val.toUInt32 &&& 1 != 0)
           else if kf.val = 14 then ((rc.val.toUInt32 >>> 1) &&& 1 != 0)
           else false) := by decide
    have hke : k.toNat.toUInt32 = k := by
      apply UInt32.toNat_inj.mp
      simp [Nat.toUInt32]
    have hrm_lt : (rcBits env.rm).toNat < 4 := by
      cases env.rm <;> decide
    have hrce : (rcBits env.rm).toNat.toUInt32 = rcBits env.rm := by
      apply UInt32.toNat_inj.mp
      simp [Nat.toUInt32]
    have := hfin ⟨(rcBits env.rm).toNat, hrm_lt⟩ ⟨k.toNat, hk⟩
    simpa [hke, hrce] using this
  rw [hb _ 0 (by decide), hb _ 1 (by decide), hb _ 2 (by decide), hb _ 3 (by decide),
      hb _ 4 (by decide), hb _ 5 (by decide), hb _ 6 (by decide), hb _ 7 (by decide),
      hb _ 8 (by decide), hb _ 9 (by decide), hb _ 10 (by decide), hb _ 11 (by decide),
      hb _ 12 (by decide), hrc, hb _ 15 (by decide)]
  match hn : k.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    have hke : k = k.toNat.toUInt32 :=
      (UInt32.toNat_inj.mp (by
        simp [Nat.toUInt32])).symm
    rw [hke, hn]; simp
  | n + 16 => omega

/-- `toMxcsr` round-trips through `ofMxcsr` for all standard IEEE rounding modes. -/
theorem ofMxcsr_toMxcsr (env : Environment)
    (hrm : env.rm = .nearestEven ∨ env.rm = .down ∨ env.rm = .up ∨ env.rm = .towardZero) :
    ofMxcsr env.toMxcsr = env := by
  have hrc : rmOfRc (env.toMxcsr >>> 13) = env.rm := by
    have h13 := testBit_toMxcsr_of_lt16 env 13 (by decide)
    have h14 := testBit_toMxcsr_of_lt16 env 14 (by decide)
    have hmod : ((env.toMxcsr >>> 13) &&& 3) = rcBits env.rm := by
      have hrm_lt : (rcBits env.rm).toNat < 4 := by
        rcases hrm with h | h | h | h <;> (simp [h, rcBits]; try decide)
      apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq; intro i
      match i with
      | 0 =>
        have : ((env.toMxcsr >>> 13) &&& 3).toNat.testBit 0 = testBit env.toMxcsr 13 := by
          unfold testBit
          rw [UInt32.toNat_and, Nat.testBit_and,
            show (3 : UInt32).toNat.testBit 0 = true from rfl, Bool.and_true,
            UInt32.toNat_shiftRight, show (13 : UInt32).toNat % 32 = 13 from rfl,
            Nat.testBit_shiftRight, Nat.add_zero,
            uint32_testBit_eq env.toMxcsr 13 (by decide)]
          rfl
        rw [this, h13]
        rcases hrm with h | h | h | h <;> (simp [h, rcBits]; try decide)
      | 1 =>
        have : ((env.toMxcsr >>> 13) &&& 3).toNat.testBit 1 = testBit env.toMxcsr 14 := by
          unfold testBit
          rw [UInt32.toNat_and, Nat.testBit_and,
            show (3 : UInt32).toNat.testBit 1 = true from rfl, Bool.and_true,
            UInt32.toNat_shiftRight, show (13 : UInt32).toNat % 32 = 13 from rfl,
            Nat.testBit_shiftRight,
            uint32_testBit_eq env.toMxcsr 14 (by decide)]
          rfl
        rw [this, h14]
        rcases hrm with h | h | h | h <;> (simp [h, rcBits]; try decide)
      | i + 2 =>
        have hlt1 : ((env.toMxcsr >>> 13) &&& 3).toNat < 2 ^ (i + 2) := by
          have : ((env.toMxcsr >>> 13) &&& 3).toNat ≤ 3 := by
            rw [UInt32.toNat_and]; exact Nat.and_le_right
          have : 4 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ i + 2 by omega)
          omega
        have hlt2 : (rcBits env.rm).toNat < 2 ^ (i + 2) := by
          have h4 : 4 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ i + 2 by omega)
          have hrc4 : (rcBits env.rm).toNat < 4 := by rcases hrm with h | h | h | h <;> (simp [h, rcBits]; try decide)
          omega
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
    unfold rmOfRc; rw [hmod]
    rcases hrm with h | h | h | h <;> (simp [h, rcBits]; try rfl)
  have h0  : testBit env.toMxcsr 0  = env.flags.invalid       := testBit_toMxcsr_of_lt16 env 0  (by decide)
  have h1  : testBit env.toMxcsr 1  = env.flags.denormal      := testBit_toMxcsr_of_lt16 env 1  (by decide)
  have h2  : testBit env.toMxcsr 2  = env.flags.divByZero     := testBit_toMxcsr_of_lt16 env 2  (by decide)
  have h3  : testBit env.toMxcsr 3  = env.flags.overflow      := testBit_toMxcsr_of_lt16 env 3  (by decide)
  have h4  : testBit env.toMxcsr 4  = env.flags.underflow     := testBit_toMxcsr_of_lt16 env 4  (by decide)
  have h5  : testBit env.toMxcsr 5  = env.flags.precision     := testBit_toMxcsr_of_lt16 env 5  (by decide)
  have h6  : testBit env.toMxcsr 6  = env.daz                 := testBit_toMxcsr_of_lt16 env 6  (by decide)
  have h7  : testBit env.toMxcsr 7  = env.invalidMask         := testBit_toMxcsr_of_lt16 env 7  (by decide)
  have h8  : testBit env.toMxcsr 8  = env.denormalMask        := testBit_toMxcsr_of_lt16 env 8  (by decide)
  have h9  : testBit env.toMxcsr 9  = env.divByZeroMask       := testBit_toMxcsr_of_lt16 env 9  (by decide)
  have h10 : testBit env.toMxcsr 10 = env.overflowMask        := testBit_toMxcsr_of_lt16 env 10 (by decide)
  have h11 : testBit env.toMxcsr 11 = env.underflowMask       := testBit_toMxcsr_of_lt16 env 11 (by decide)
  have h12 : testBit env.toMxcsr 12 = env.precisionMask       := testBit_toMxcsr_of_lt16 env 12 (by decide)
  have h15 : testBit env.toMxcsr 15 = env.ftz                 := testBit_toMxcsr_of_lt16 env 15 (by decide)
  unfold ofMxcsr
  rw [hrc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15]

end Environment

end Spec
end IxFP
