import IxCCAiur.Gadgets
import IxCCAiur.WorldCheck
import Aiur.Library.U32.Correctness

/-! # Core Definitions for Typed 56-bit and `UInt32` Gadgets (`IxCCAiur.TypedGadgetsDefs`)

Extracted from `IxCCAiur.TypedGadgets` so `IxCCAiur.Blake3Core` and downstream
crypto/IO modules can depend on `FieldCompatible64` and `isU32Val` without waiting on
`TypedWorld` or the 3,600-line `TypedGadgets` proof suite. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedGadgets

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World

/-! ## Field Compatibility Below Goldilocks (`2^64 - 2^32 + 1`) -/

/-- Exact Goldilocks modulus bound `2^64 - 2^32 + 1 = 18446744069414584321`. -/
def fieldBound64 : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- Natural casts are injective below `2^64 - 2^32 + 1` (the Goldilocks prime),
ensuring exact 32×32 products (`(2^32 - 1)^2 = 2^64 - 2^33 + 1 < fieldBound64`)
and exact 56-bit arithmetic (`sub_borrow_56`, `mul_56`, `divmod_56`, `pow_56`,
`gcd_56`, `shl_56`, `shr_56`) with zero field wraparound. -/
def FieldCompatible64 (F : Type) [NatCast F] : Prop :=
  Set.InjOn (Nat.cast : Nat → F) (Set.Iio fieldBound64)

theorem FieldCompatible64.of_charP (F : Type) [AddGroupWithOne F] (p : Nat) [CharP F p]
    (large : fieldBound64 ≤ p) : FieldCompatible64 F := by
  intro a ha b hb equal
  exact CharP.natCast_injOn_Iio F p (lt_of_lt_of_le ha large) (lt_of_lt_of_le hb large) equal

theorem FieldCompatible64.of_charZero (F : Type) [AddMonoidWithOne F] [CharZero F] :
    FieldCompatible64 F := by
  intro a _ b _ equal
  exact Nat.cast_injective equal

/-- Goldilocks (`ZMod 18446744069414584321`) satisfies `FieldCompatible64`. -/
theorem fieldCompatible64_goldilocks : FieldCompatible64 U32.Goldilocks.F :=
  FieldCompatible64.of_charP U32.Goldilocks.F U32.Goldilocks.modulus (by decide)

theorem FieldCompatible64.toFieldCompatible {F : Type} [NatCast F] (fc : FieldCompatible64 F) :
    FieldCompatible F := by
  intro a ha b hb equal
  have hlt : 2 ^ 57 < fieldBound64 := by decide
  exact fc (lt_trans ha hlt) (lt_trans hb hlt) equal

theorem FieldCompatible64.toU32Compatible {F : Type} [NatCast F] (fc : FieldCompatible64 F) :
    U32.Compatible F := by
  intro a ha b hb equal
  have hlt : 3 * U32.base < fieldBound64 := by decide
  exact fc (lt_trans ha hlt) (lt_trans hb hlt) equal

theorem FieldCompatible64.toU64Compatible {F : Type} [NatCast F] (fc : FieldCompatible64 F) :
    U64.Compatible F :=
  fc.toFieldCompatible.u64

section Field64Facts

variable {F : Type} [Field F]

theorem FieldCompatible64.natCast_inj (fc : FieldCompatible64 F) {a b : Nat}
    (ha : a < fieldBound64) (hb : b < fieldBound64) (heq : (a : F) = (b : F)) : a = b :=
  fc ha hb heq

theorem FieldCompatible64.natCast_inj56 (fc : FieldCompatible64 F) {a b : Nat}
    (ha : a < natLimit) (hb : b < natLimit) (heq : (a : F) = (b : F)) : a = b :=
  fc.toFieldCompatible.natCast_inj56 ha hb heq

theorem FieldCompatible64.ne_zero_of_pos (fc : FieldCompatible64 F) {a : Nat}
    (hpos : 0 < a) (hlt : a < fieldBound64) : (a : F) ≠ 0 := by
  intro h
  have h0 : a = 0 := fc.natCast_inj hlt (by unfold fieldBound64; omega) (by simp [h])
  omega

theorem FieldCompatible64.ne_zero_of_pos56 (fc : FieldCompatible64 F) {a : Nat}
    (hpos : 0 < a) (hlt : a < natLimit) : (a : F) ≠ 0 :=
  fc.toFieldCompatible.ne_zero_of_pos hpos (lt_trans hlt (by unfold natLimit; omega))

end Field64Facts

section U32ValDef

variable {F : Type} [Field F] [DecidableEq F]

/-- Checked 32-bit word value: 4 little-endian byte fields `< 256` packing to `n`. -/
def isU32Val (n : Nat) (v : SourceValue F) : Prop :=
  ∃ b0 b1 b2 b3 : Nat,
    b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    n = U32.pack b0 b1 b2 b3 ∧
    v = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]

omit [DecidableEq F] in
theorem isU32Val_lt {n : Nat} {v : SourceValue F} (hv : isU32Val n v) : n < U32.base := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, _⟩ := hv
  exact U32.pack_lt h0 h1 h2 h3

omit [DecidableEq F] in
theorem isU32Val_lt_natLimit {n : Nat} {v : SourceValue F} (hv : isU32Val n v) : n < natLimit :=
  lt_trans (isU32Val_lt hv) (by decide)

theorem evalExpr_call3_inv {world : World F} {locals : Environment F Nat}
    {name : String} {a b c : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [a, b, c]) h r h') :
    ∃ va vb vc h1 h2 hm,
      EvalExpr world [] locals a h va h1 ∧
      EvalExpr world [] locals b h1 vb h2 ∧
      EvalExpr world [] locals c h2 vc hm ∧
      EvalFn world name [va, vb, vc] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with
  | cons ha ht1 =>
    cases ht1 with
    | cons hb ht2 =>
      cases ht2 with
      | cons hc ht3 =>
        cases ht3
        exact ⟨_, _, _, _, _, _, ha, hb, hc, hcal⟩

theorem evalExpr_array4_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h3 ∧
      EvalExpr world types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

/-- Operational contract for `UInt8::from_fields(a, b) -> (U8, U8)`: verifies both
arguments are `< 256` field elements and leaves the heap unchanged. -/
def U8FromFieldsSpec (world : World F) : Prop :=
  ∀ v1 v2 h r h',
    EvalFn world "UInt8::from_fields" [v1, v2] h r h' →
    r = .tuple [v1, v2] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F)

theorem evalExpr_match_lit_wild_inv {world : World F} {locals : Environment F Nat}
    {scrut e0 e1 : Aiur.Generic.Expr F} {c : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.matchValue scrut [(.literal c, e0), (.wildcard, e1)]) h r h') :
    ∃ v hm,
      EvalExpr world [] locals scrut h v hm ∧
      ((v = .field c ∧ EvalExpr world [] locals e0 hm r h') ∨
       (v ≠ .field c ∧ EvalExpr world [] locals e1 hm r h')) := by
  cases ev with
  | matchValue evs hsel hbr =>
    rename_i v hm bindings body
    cases v with
    | field x =>
      by_cases hxc : x = c
      · subst hxc
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨.field x, hm, evs, Or.inl ⟨rfl, hbr⟩⟩
      · have hcx : c ≠ x := Ne.symm hxc
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings, hcx] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨.field x, hm, evs, Or.inr ⟨fun h => hxc (Value.field.inj h), hbr⟩⟩
    | tuple vs =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.tuple vs, hm, evs, Or.inr ⟨by simp, hbr⟩⟩
    | ptr p a =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.ptr p a, hm, evs, Or.inr ⟨by simp, hbr⟩⟩
    | construct en ctor xs =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.construct en ctor xs, hm, evs, Or.inr ⟨by simp, hbr⟩⟩

/-- Operational contracts for the `UInt8`/`UInt32` library functions used by
`TypedLower`'s `u32_*` gadgets. -/
structure U32Contracts (world : World F) : Prop where
  u8_to_field : ∀ v h r h',
    EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  to_bytes : ∀ n w h r h', isU32Val n w →
    EvalFn world "UInt32::to_bytes" [w] h r h' → r = w ∧ h' = h
  compact : ∀ n w h r h', isU32Val n w →
    EvalFn world "UInt32::compact" [w] h r h' → r = .field (n : F) ∧ h' = h
  compact_field : ∀ v h r h',
    EvalFn world "UInt32::compact_field" [v] h r h' → r = v ∧ h' = h
  from_fields : ∀ v0 v1 v2 v3 h r h',
    EvalFn world "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' →
    ∃ b0 b1 b2 b3 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      isU32Val (U32.pack b0 b1 b2 b3) r ∧ h' = h
  from_field : ∀ v h r h',
    EvalFn world "UInt32::from_field" [v] h r h' →
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Val n r ∧ h' = h

end U32ValDef

end IxCC.AiurBackend.TypedGadgets

namespace IxCC.AiurBackend.TypedWorld

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

/-- Operational specification of `U8Byte::check`: verifies that its single argument
is a field element in `[0, 255]` and leaves the heap unchanged. -/
def U8ByteSpec {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop :=
  ∀ v h r h',
    EvalFn world "U8Byte::check" [v] h r h' →
    r = .tuple [] ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)

end IxCC.AiurBackend.TypedWorld

namespace IxCC.AiurBackend.TypedGadgets

open Aiur.Generic.SourceSemantics

/-- Unified byte range-check hypothesis parameterized by `TypedLower`'s `usePair : Bool`:
* `false` (`TableTier.byte256`): slim 256-row `U8Byte::check` map (`TypedWorld.U8ByteSpec`);
* `true` (`TableTier.u32` / `TableTier.u64`): `UInt8::from_fields` backed by `UInt8::range_pair`. -/
def ByteCheckSpec {F : Type} [Field F] [DecidableEq F] (world : World F) : Bool → Prop
  | false => TypedWorld.U8ByteSpec world
  | true => U8FromFieldsSpec world

end IxCC.AiurBackend.TypedGadgets
