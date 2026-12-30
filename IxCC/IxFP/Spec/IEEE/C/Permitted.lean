/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.C.Basic
import IxFP.Spec.IEEE.Spec.Generic
import IxFP.Spec.IEEE.Spec.Bijection

/-!
# Results C permits, for any target

C (Annex F) fixes every result bit of an operation except where it says
otherwise.  This module states, for each value-returning operation, which
results C permits (`BinOp.Permitted`, `UnOp.Permitted`, `FmaPermitted`,
`ConvertPermitted`, `CopysignPermitted`, `ToIntPermitted`), against a
**target-independent reference**: the IEEE 754 operations of the generic
specification under the reference policy `refPolicy` (no flushing; its NaN
rules only decide *that* a result is a NaN, which every lawful policy
agrees on), in the default environment (round to nearest, ties to even),
and the C definitions of `fmin`, `fmax` and `copysign`
(`IEEEFloat/C/Basic.lean`).  An architecture proves that its results are
permitted; it cannot choose the expected result (x86:
`X86Float/C/Permitted.lean`).  The rules, in priority order:

* **`-x`, `fabs` and `copysign`** are sign-bit operations (C11 F.3,
  F.10.8.1; IEEE 754-2019 §5.5.1, where `negate`, `abs` and `copySign` are
  quiet operations that change only the sign bit, signalling NaNs
  included): the permitted result is exactly the sign-bit result
  (`Spec.neg`, `Spec.abs`, `copysign`), for every operand.
* **Same-format conversions** are the identity (a cast to the operand's own
  type, C11 §6.5.4p5–6; IEEE 754-2019 §5.5.1 `copy`): the permitted result
  is the operand itself, NaN sign and payload included, for every operand.
* **Signalling-NaN operands** of the other operations: C11 F.2.1 does not
  define the behaviour of signalling NaNs, so if any operand is a
  signalling NaN, every result is permitted.
* **`fmin`/`fmax` of two zeros of opposite signs**: C11 F.10.9.2–3 permit
  either zero, so both operands are accepted.
* **Otherwise** (`+ - * /`, `sqrt`, `fma`, conversions between different
  formats, `fmin`/`fmax`): a NaN result must be a *quiet* NaN (C11 F.2.1;
  IEEE 754-2019 §6.2), with any sign and payload.  A non-NaN result is the
  reference result exactly; in particular, if exactly one operand of
  `fmin`/`fmax` is a (quiet) NaN, the result is exactly the other operand.
  `QuietRel r x` says this of a result `r` where the reference is `x`.
* **Float to integer** (`(int)x`, C11 6.3.1.4 and F.4): truncation toward
  zero.  If the operand is a NaN or an infinity, or its integral part is out
  of range, invalid is raised and the value is unspecified; otherwise the
  value is the integral part and invalid is not raised.  An integral operand
  in range raises no exception; whether inexact is raised for a non-integral
  operand is unspecified (F.4); the other C exceptions are not raised.

**Encoding assumption.** "Quiet" is read with the encoding IEEE 754-2019
§6.2.1 recommends (x86-64 and AArch64 use it): a NaN is quiet when the most
significant bit of its trailing significand is set (`Bits.isQNaN`).  The
predicates are not correct for targets with the opposite convention, such
as legacy MIPS.

The predicates relative to an arbitrary expected-result function
(`BinOp.PermittedBy` and the rest) are the building blocks; the C contract
is their instance at the reference.  `…permitted_iff_ref` make the
predicates explicit.  All of them are decidable.
`toInt_permitted` says that a policy's float-to-integer conversion
(truncating) is permitted when the policy does not flush its inputs and its
`intInvalid` raises invalid and none of divide-by-zero, overflow and
underflow; `IEEEFloat/Theory/PolicyBits.lean` gives the comparison of an
architecture's arithmetic results with the reference.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-! ## Quiet-NaN results -/

/-- `r` is a result C permits for an operation whose expected result is `x`
and whose NaN results must be quiet: a non-NaN `x` is forced exactly; a NaN
`x` allows any quiet NaN. -/
def QuietRel (r x : Bits f) : Prop :=
  (x.isNaN = false → r = x) ∧ (x.isNaN = true → r.isQNaN = true)

instance (r x : Bits f) : Decidable (QuietRel r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit form of `QuietRel`. -/
theorem permitted_iff (x r : Bits f) :
    QuietRel r x ↔ if x.isNaN then r.isQNaN = true else r = x := by
  unfold QuietRel
  cases x.isNaN <;> simp

private theorem isQNaN_of_not_isSNaN {a : Bits f} (hn : a.isNaN = true) (hs : a.isSNaN = false) :
    a.isQNaN = true := by
  unfold Bits.isQNaN Bits.isNaN Bits.isSNaN at *
  generalize decode a = v at *
  cases v with
  | nan s m =>
    simp only [Value.isQNaN, Value.isSNaN, Value.cls] at *
    split at hs <;> simp_all
  | inf s => simp [Value.isNaN] at hn
  | finite s be m => simp [Value.isNaN] at hn

/-- A result that is not a signalling NaN is permitted for itself. -/
theorem QuietRel.of_not_isSNaN {x : Bits f} (hx : x.isSNaN = false) : QuietRel x x :=
  ⟨fun _ => rfl, fun h => isQNaN_of_not_isSNaN h hx⟩

/-- `QuietRel` depends on the expected result only through whether it is a
NaN and, if it is not, its bits: an evaluation `e` that is a NaN exactly
when the reference `x` is, and equal to it when it is not, may replace it. -/
theorem QuietRel.of_agree {r e x : Bits f} (h : QuietRel r e) (hn : e.isNaN = x.isNaN)
    (he : x.isNaN = false → e = x) : QuietRel r x :=
  ⟨fun hx => (h.1 (hn.trans hx)).trans (he hx), fun hx => h.2 (hn.trans hx)⟩

/-! ## The reference -/

/-- The quiet NaN of sign `s` with zero payload, the reference's NaN result. -/
def refQNaN (f : Format) (s : Bool) : Bits f := encode (.nan s (Value.quietBit f))

theorem refQNaN_isNaN (hf : f.WF) (s : Bool) : (refQNaN f s).isNaN = true := by
  have hlt : Value.quietBit f < 2 ^ f.fracBits := by
    unfold Value.quietBit
    exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)
  show (decode (encode (Value.nan s (Value.quietBit f) : Value f))).isNaN = true
  rw [decode_encode (v := (Value.nan s (Value.quietBit f) : Value f))
    (show 0 < Value.quietBit f ∧ Value.quietBit f < 2 ^ f.fracBits from ⟨Nat.two_pow_pos _, hlt⟩)]
  rfl

/-- The NaN rules of the reference: a quiet NaN with the sign of the first
NaN operand and zero payload; the positive one as the default NaN.  C
permits any quiet NaN for each of these, so the choice only decides *that*
a result is a NaN. -/
def refNaN : NaNRules where
  nan1 a := if a.isNaN then some (refQNaN _ a.sign, { invalid := a.isSNaN }) else none
  nan2 a b :=
    if a.isNaN || b.isNaN then
      some (refQNaN _ (if a.isNaN then a else b).sign, { invalid := a.isSNaN || b.isSNaN })
    else none
  nan3 x y z :=
    if x.isNaN || y.isNaN || z.isNaN then
      some (refQNaN _ (if x.isNaN then x else if y.isNaN then y else z).sign,
        { invalid := x.isSNaN || y.isSNaN || z.isSNaN })
    else none
  defaultNaN f := refQNaN f false
  convert _ dst a := (refQNaN dst a.sign, { invalid := a.isSNaN })

theorem refNaN_lawful : refNaN.Lawful where
  nan1_none _ ha := by simp [refNaN, ha]
  nan2_none _ _ ha hb := by simp [refNaN, ha, hb]
  nan3_none _ _ _ hx hy hz := by simp [refNaN, hx, hy, hz]
  defaultNaN_isNaN f hf := refQNaN_isNaN hf false

/-- The reference policy: IEEE 754 arithmetic without flushing, tininess
after rounding, the reference NaN rules, no denormal-operand flag, and
(for float-to-integer conversions) the unspecified value `0` with invalid. -/
def refPolicy : Policy where
  nan := refNaN
  fmaZeroInfQNaN := false
  tininess := .afterRounding
  denormalOperand := false
  flushInput _ := none
  flushOutput _ := none
  exactTinyUnderflow := false
  convertHook _ _ _ _ := none
  intInvalid _ w _ := (0#w, { invalid := true })

/-! ## The operations -/

/-- Value-returning binary operations of the C view. -/
inductive BinOp
  | add | sub | mul | div | fmin | fmax
  deriving DecidableEq, Repr

/-- Value-returning unary operations of the C view. -/
inductive UnOp
  | sqrt | neg | fabs
  deriving DecidableEq, Repr

/-- The case in which C leaves the choice open between the operands: `fmin`
or `fmax` of two zeros of opposite signs (C11 F.10.9.2–3). -/
def BinOp.zeroTie (op : BinOp) (a b : Bits f) : Bool :=
  (op == .fmin || op == .fmax) && a.isZero && b.isZero && a.sign != b.sign

/-- The sign-bit operations, whose result is exact (`-x` and `fabs`). -/
def UnOp.isExact : UnOp → Bool
  | .sqrt => false
  | .neg | .fabs => true

theorem BinOp.isZero_of_zeroTie {op : BinOp} {a b : Bits f} (h : op.zeroTie a b = true) :
    a.isZero = true ∧ b.isZero = true := by
  unfold BinOp.zeroTie at h
  cases ha : a.isZero <;> cases hb : b.isZero <;> simp_all

/-- The reference result of a binary operation, in the default environment. -/
def BinOp.ref (f : Format) : BinOp → Bits f → Bits f → Bits f
  | .add, a, b => (Spec.add refPolicy f .nearestEven a b).1
  | .sub, a, b => (Spec.sub refPolicy f .nearestEven a b).1
  | .mul, a, b => (Spec.mul refPolicy f .nearestEven a b).1
  | .div, a, b => (Spec.div refPolicy f .nearestEven a b).1
  | .fmin, a, b => C.fmin a b
  | .fmax, a, b => C.fmax a b

/-- The reference result of a unary operation, in the default environment. -/
def UnOp.ref (f : Format) : UnOp → Bits f → Bits f
  | .sqrt, a => (Spec.sqrt refPolicy f .nearestEven a).1
  | .neg, a => Spec.neg f a
  | .fabs, a => Spec.abs f a

/-- The reference result of `fma`, in the default environment. -/
def fmaRef (f : Format) (x y z : Bits f) : Bits f :=
  (Spec.fma refPolicy f .nearestEven x y z).1

/-- The reference result of a conversion from `src` to `dst`, in the
default environment. -/
def convertRef (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.convert refPolicy .nearestEven src dst a).1

/-! ## Permitted results relative to an expected result -/

/-- `r` is permitted as the result of `op a b` where `expected op a b` is
the expected result: anything if an operand is a signalling NaN (C11
F.2.1); either zero for an `fmin`/`fmax` zero tie; otherwise `QuietRel`
with the expected result. -/
def BinOp.PermittedBy (expected : BinOp → Bits f → Bits f → Bits f) (op : BinOp) (a b r : Bits f) :
    Prop :=
  if (a.isSNaN || b.isSNaN) then True
  else if op.zeroTie a b then r = a ∨ r = b else QuietRel r (expected op a b)

/-- `r` is permitted as the result of `op a`: exactly the expected result
for `-x` and `fabs`, whatever `a` (signalling NaNs included); for `sqrt`,
anything if `a` is a signalling NaN and `QuietRel` with the expected result
otherwise. -/
def UnOp.PermittedBy (expected : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) : Prop :=
  if op.isExact then r = expected op a
  else if a.isSNaN then True else QuietRel r (expected op a)

/-- `r` is permitted as the result of `fma x y z`: anything if an operand is
a signalling NaN, otherwise `QuietRel` with the expected result. -/
def FmaPermittedBy (expected : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) : Prop :=
  if (x.isSNaN || y.isSNaN || z.isSNaN) then True else QuietRel r (expected x y z)

/-- `r` is permitted as the result of converting `a` from `src` to `dst`:
`a` itself if the formats are equal (signalling NaNs included); otherwise
anything if `a` is a signalling NaN, and `QuietRel` with the expected result
if not. -/
def ConvertPermittedBy {src dst : Format} (expected : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) : Prop :=
  if h : src = dst then r = h ▸ a
  else if a.isSNaN then True else QuietRel r (expected a)

instance BinOp.decPermittedBy (expected : BinOp → Bits f → Bits f → Bits f) (op : BinOp)
    (a b r : Bits f) : Decidable (op.PermittedBy expected a b r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance UnOp.decPermittedBy (expected : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) :
    Decidable (op.PermittedBy expected a r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance decFmaPermittedBy (expected : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) :
    Decidable (FmaPermittedBy expected x y z r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance decConvertPermittedBy {src dst : Format} (expected : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) : Decidable (ConvertPermittedBy expected a r) :=
  inferInstanceAs (Decidable (dite _ _ _))

/-! ## The C contract -/

/-- C permits `r` as the result of `op a b` (`+ - * /`, `fmin`, `fmax`):
`PermittedBy` at the reference. -/
def BinOp.Permitted (op : BinOp) (a b r : Bits f) : Prop := op.PermittedBy (BinOp.ref f) a b r

/-- C permits `r` as the result of `op a` (`sqrt`, `-x`, `fabs`):
`PermittedBy` at the reference. -/
def UnOp.Permitted (op : UnOp) (a r : Bits f) : Prop := op.PermittedBy (UnOp.ref f) a r

/-- C permits `r` as the result of `fma x y z`: `FmaPermittedBy` at the
reference. -/
def FmaPermitted (x y z r : Bits f) : Prop := FmaPermittedBy (fmaRef f) x y z r

/-- C permits `r` as the result of converting `a` from `src` to `dst`:
`ConvertPermittedBy` at the reference (a same-format conversion is the
identity, C11 §6.5.4p5–6). -/
def ConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) : Prop :=
  ConvertPermittedBy (convertRef src dst) a r

/-- C permits `r` as the result of `copysign(x, y)`: exactly `copysign x y`,
NaNs included, signalling ones too (F.10.8.1: the result is exact; IEEE
754-2019 §5.5.1 `copySign` is a quiet operation). -/
def CopysignPermitted (x y r : Bits f) : Prop := r = copysign x y

/-- The C exceptions a float-to-integer conversion may raise besides invalid
and inexact: none (no divide-by-zero, overflow or underflow). -/
def toIntFlagsOK (fl : Flags) : Bool := !fl.divByZero && !fl.overflow && !fl.underflow

/-- C permits the value `r` and the flags `fl` for the conversion of `a` to a
`w`-bit integer type (`signed` or not), `(T)a` (C11 6.3.1.4 and F.4):
anything if `a` is a signalling NaN (F.2.1); otherwise the integral part of
`a` (truncation toward zero), without invalid, when `a` is finite and its
integral part is in range, and invalid with any value when it is not (a
NaN, an infinity, or out of range).  An in-range integral operand raises no
exception (F.4), so not inexact either; for a non-integral in-range operand
inexact is unconstrained (F.4 leaves it unspecified).  Divide-by-zero,
overflow and underflow are never raised, and the denormal flag, which is not
a C exception, is unconstrained. -/
def ToIntPermitted (signed : Bool) (w : Nat) (a : Bits f) (r : BitVec w) (fl : Flags) : Prop :=
  if a.isSNaN then True
  else toIntFlagsOK fl = true ∧
    (match Spec.toInt? f (bif signed then -(2 ^ (w - 1) : Int) else 0)
        (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a with
    | some t => decide (r = BitVec.ofInt w t) && !fl.invalid &&
        (!fl.precision || ((t : Rat) != (decode a).rat))
    | none => fl.invalid) = true

instance BinOp.decPermitted (op : BinOp) (a b r : Bits f) : Decidable (BinOp.Permitted op a b r) :=
  inferInstanceAs (Decidable (op.PermittedBy _ a b r))
instance UnOp.decPermitted (op : UnOp) (a r : Bits f) : Decidable (UnOp.Permitted op a r) :=
  inferInstanceAs (Decidable (op.PermittedBy _ a r))
instance decFmaPermitted (x y z r : Bits f) : Decidable (FmaPermitted x y z r) :=
  inferInstanceAs (Decidable (FmaPermittedBy _ x y z r))
instance decConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) :
    Decidable (ConvertPermitted src dst a r) :=
  inferInstanceAs (Decidable (ConvertPermittedBy _ a r))
instance decCopysignPermitted (x y r : Bits f) : Decidable (CopysignPermitted x y r) :=
  inferInstanceAs (Decidable (_ = _))
instance decToIntPermitted (signed : Bool) (w : Nat) (a : Bits f) (r : BitVec w) (fl : Flags) :
    Decidable (ToIntPermitted signed w a r fl) :=
  inferInstanceAs (Decidable (ite _ _ _))

/-! ## Explicit forms -/

theorem BinOp.permittedBy_iff (expected : BinOp → Bits f → Bits f → Bits f) (op : BinOp)
    (a b r : Bits f) :
    op.PermittedBy expected a b r ↔
      if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (expected op a b).isNaN then r.isQNaN = true else r = expected op a b := by
  unfold BinOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem UnOp.permittedBy_iff (expected : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) :
    op.PermittedBy expected a r ↔
      if op.isExact then r = expected op a
      else if a.isSNaN then True
      else if (expected op a).isNaN then r.isQNaN = true else r = expected op a := by
  unfold UnOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem fmaPermittedBy_iff (expected : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) :
    FmaPermittedBy expected x y z r ↔
      if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (expected x y z).isNaN then r.isQNaN = true else r = expected x y z := by
  unfold FmaPermittedBy
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem convertPermittedBy_iff {src dst : Format} (expected : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) :
    ConvertPermittedBy expected a r ↔
      if h : src = dst then r = h ▸ a
      else if a.isSNaN then True
      else if (expected a).isNaN then r.isQNaN = true else r = expected a := by
  unfold ConvertPermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem BinOp.permitted_iff_ref (op : BinOp) (a b r : Bits f) :
    BinOp.Permitted op a b r ↔
      if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (BinOp.ref f op a b).isNaN then r.isQNaN = true else r = BinOp.ref f op a b :=
  BinOp.permittedBy_iff _ op a b r

theorem UnOp.permitted_iff_ref (op : UnOp) (a r : Bits f) :
    UnOp.Permitted op a r ↔
      if op.isExact then r = UnOp.ref f op a
      else if a.isSNaN then True
      else if (UnOp.ref f op a).isNaN then r.isQNaN = true else r = UnOp.ref f op a :=
  UnOp.permittedBy_iff _ op a r

theorem fmaPermitted_iff_ref (x y z r : Bits f) :
    FmaPermitted x y z r ↔
      if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (fmaRef f x y z).isNaN then r.isQNaN = true else r = fmaRef f x y z :=
  fmaPermittedBy_iff _ x y z r

theorem convertPermitted_iff_ref (src dst : Format) (a : Bits src) (r : Bits dst) :
    ConvertPermitted src dst a r ↔
      if h : src = dst then r = h ▸ a
      else if a.isSNaN then True
      else if (convertRef src dst a).isNaN then r.isQNaN = true else r = convertRef src dst a :=
  convertPermittedBy_iff _ a r

/-- `-x` permits exactly the sign-flipped operand, for every operand
(signalling NaNs included). -/
theorem UnOp.permitted_neg_iff (a r : Bits f) :
    UnOp.Permitted .neg a r ↔ r = Spec.neg f a := by
  unfold UnOp.Permitted UnOp.PermittedBy; simp [UnOp.isExact, UnOp.ref]
/-- `fabs` permits exactly the operand with its sign cleared, for every operand. -/
theorem UnOp.permitted_fabs_iff (a r : Bits f) :
    UnOp.Permitted .fabs a r ↔ r = Spec.abs f a := by
  unfold UnOp.Permitted UnOp.PermittedBy; simp [UnOp.isExact, UnOp.ref]

/-- A same-format conversion permits exactly the operand, for every operand
(signalling NaNs included). -/
theorem convertPermitted_self_iff (a r : Bits f) :
    ConvertPermitted f f a r ↔ r = a := by
  unfold ConvertPermitted ConvertPermittedBy; simp

/-- `copysign` permits exactly `copysign x y`, for every operand. -/
theorem copysignPermitted_iff (x y r : Bits f) :
    CopysignPermitted x y r ↔ r = copysign x y := Iff.rfl

/-! ## Witnesses -/

/-- `copysign` is permitted. -/
theorem copysign_permitted (x y : Bits f) : CopysignPermitted x y (copysign x y) := rfl

/-- The identity is a permitted same-format conversion. -/
theorem convertPermitted_self (a : Bits f) : ConvertPermitted f f a a :=
  (convertPermitted_self_iff a a).2 rfl

/-- A policy's truncating float-to-integer conversion is permitted if the
policy does not flush the operand and its `intInvalid` raises invalid and
none of divide-by-zero, overflow and underflow. -/
theorem toInt_permitted (P : Policy) (hfl : P.flushInput f = none)
    (hinv : ∀ (signed : Bool) (w : Nat) (a : Bits f),
      (P.intInvalid signed w a).2.invalid = true ∧ toIntFlagsOK (P.intInvalid signed w a).2 = true)
    (signed : Bool) (w : Nat) (a : Bits f) :
    ToIntPermitted signed w a (Spec.toInt P f .towardZero signed w a).1
      (Spec.toInt P f .towardZero signed w a).2 := by
  unfold ToIntPermitted
  split
  · trivial
  unfold Spec.toInt Policy.unpack1
  rw [hfl]
  simp only [← Spec.toIntRound?_towardZero]
  split
  · rename_i t h; simp only [h]; exact ⟨rfl, by simp⟩
  · rename_i h; simp only [h]; exact ⟨(hinv _ _ _).2, (hinv _ _ _).1⟩

/-- The reference conversion to integers is permitted. -/
theorem toInt_ref_permitted (signed : Bool) (w : Nat) (a : Bits f) :
    ToIntPermitted signed w a (Spec.toInt refPolicy f .towardZero signed w a).1
      (Spec.toInt refPolicy f .towardZero signed w a).2 :=
  toInt_permitted refPolicy rfl (fun _ _ _ => ⟨rfl, rfl⟩) signed w a

end C
end IEEEFloat
