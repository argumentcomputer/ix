import IxCCAiur.PeepholeDefs
import IxCCAiur.Gadgets
import IxCCAiur.Backward
import Aiur.Library.U32.Correctness

/-! # Operational `UInt32` Peephole Contracts & Syntactic Predicates (`IxCCAiur.PeepholeContracts`)

Extracted from `IxCCAiur.Peephole` so downstream proof modules (`TypedBackwardCore`,
`InlineFuseCore`) can depend on `U32Contracts`, `isU32Val`, `allLitsLt`, `literalsBounded`,
and `ConstEnvOk` without waiting on the full `Peephole` backward-simulation proofs. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Peephole

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit)
open IxCC.AiurBackend.Gadgets

def rotr8Nat (x : Nat) : Nat := (x >>> 8) ||| ((x <<< 24) % U32.base)
def rotr16Nat (x : Nat) : Nat := (x >>> 16) ||| ((x <<< 16) % U32.base)
def rotr12Nat (x : Nat) : Nat := (x >>> 12) ||| ((x <<< 20) % U32.base)
def rotr7Nat (x : Nat) : Nat := (x >>> 7) ||| ((x <<< 25) % U32.base)

section SoundnessContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Checked 32-bit word value: 4 little-endian byte fields `< 256` packing to `n`. -/
def isU32Val (n : Nat) (v : SourceValue F) : Prop :=
  ∃ b0 b1 b2 b3 : Nat,
    b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    n = U32.pack b0 b1 b2 b3 ∧
    v = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]

omit [DecidableEq F] in
theorem isU32Val_lt {n : Nat} {v : SourceValue F} (h : isU32Val n v) : n < U32.base := by
  obtain ⟨_, _, _, _, h0, h1, h2, h3, rfl, _⟩ := h
  exact U32.pack_lt h0 h1 h2 h3

omit [DecidableEq F] in
theorem isU32Val_unique (comp : U32.Compatible F) {n m : Nat} {v : SourceValue F}
    (hn : isU32Val n v) (hm : isU32Val m v) : n = m := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := hn
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hv⟩ := hm
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hv
  have injByte : ∀ {x y : Nat}, x < 256 → y < 256 → (x : F) = (y : F) → x = y := by
    intro x y hx hy heq
    exact comp (by unfold U32.base; change x < 3 * 4294967296; omega)
      (by unfold U32.base; change y < 3 * 4294967296; omega) heq
  rw [injByte ha0 hb0 hv.1, injByte ha1 hb1 hv.2.1,
    injByte ha2 hb2 hv.2.2.1, injByte ha3 hb3 hv.2.2.2]

omit [DecidableEq F] in
theorem isU32Val_val_unique {n : Nat} {v1 v2 : SourceValue F}
    (h1 : isU32Val n v1) (h2 : isU32Val n v2) : v1 = v2 := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := h1
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hpack, rfl⟩ := h2
  unfold U32.pack at hpack
  have e0 : a0 = b0 := by omega
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  have e3 : a3 = b3 := by omega
  subst e0; subst e1; subst e2; subst e3; rfl

/-- Canonical 4-byte `SourceValue F` encoding of `n : Nat`. -/
def u32ValOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [
    .field ((n % 256 : Nat) : F),
    .field (((n / 256) % 256 : Nat) : F),
    .field (((n / 65536) % 256 : Nat) : F),
    .field (((n / 16777216) % 256 : Nat) : F)]

omit [DecidableEq F] in
theorem isU32Val_u32ValOfNat {n : Nat} (hn : n < U32.base) :
    isU32Val n (u32ValOfNat F n) := by
  refine ⟨n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    by omega, by omega, by omega, by omega, ?_, rfl⟩
  unfold U32.pack U32.base at *; omega

/-- Operational contracts over `Aiur.Generic.SourceSemantics.EvalFn` for the
`Aiur.Library.U32` primitives and lowered `u32_shr`/`u32_shl` helpers. -/
structure U32Contracts (world : World F) : Prop where
  add : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::add" [wa, wb] h r h' →
    isU32Val ((a + b) % U32.base) r ∧ h' = h
  add3 : ∀ a b c wa wb wc h r h', isU32Val a wa → isU32Val b wb → isU32Val c wc →
    EvalFn world "UInt32::add3" [wa, wb, wc] h r h' →
    isU32Val ((a + b + c) % U32.base) r ∧ h' = h
  xor : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor" [wa, wb] h r h' →
    isU32Val (Nat.xor a b) r ∧ h' = h
  or : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::or" [wa, wb] h r h' →
    isU32Val (a ||| b) r ∧ h' = h
  rotr8 : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::rotr8" [wa] h r h' →
    isU32Val (rotr8Nat a) r ∧ h' = h
  rotr16 : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::rotr16" [wa] h r h' →
    isU32Val (rotr16Nat a) r ∧ h' = h
  xor_rotr7 : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor_rotr7" [wa, wb] h r h' →
    isU32Val (rotr7Nat (Nat.xor a b)) r ∧ h' = h
  xor_rotr12 : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor_rotr12" [wa, wb] h r h' →
    isU32Val (rotr12Nat (Nat.xor a b)) r ∧ h' = h
  to_bytes : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::to_bytes" [wa] h r h' →
    r = wa ∧ h' = h
  from_bytes : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::from_bytes" [wa] h r h' →
    r = wa ∧ h' = h
  u8_from_fields : ∀ v1 v2 h r h',
    EvalFn world "UInt8::from_fields" [v1, v2] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧
      v1 = .field (a : F) ∧ v2 = .field (b : F) ∧ r = .tuple [v1, v2]
  shr : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (Lower.qualified "u32_shr") [wa, wb] h r h' →
    isU32Val (a >>> (b % 32)) r ∧ h' = h
  shl : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (Lower.qualified "u32_shl") [wa, wb] h r h' →
    isU32Val ((a <<< (b % 32)) % U32.base) r ∧ h' = h

/-- Runtime agreement invariant for `ConstEnv`: every `(nm, k)` tracked in `env` is bound in
`locals` to either a checked `isU32Val k v` word OR a raw `.field (n : F)` with `n % 2^32 = k`. -/
def ConstEnvOk (env : ConstEnv) (locals : Environment F Nat) : Prop :=
  ∀ nm k, env.lookup nm = some k →
    ∃ v, locals.find? (·.1 == nm) = some (nm, v) ∧
      (isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k)

end SoundnessContracts

mutual

/-- Every `.literal n` occurring anywhere in `e` satisfies `n < bound`. -/
def allLitsLt (bound : Nat) : Expr → Bool
  | .literal n => decide (n < bound)
  | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => allLitsLtList bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => allLitsLt bound x
  | .binary _ l r => allLitsLt bound l && allLitsLt bound r
  | .letValue _ v b => allLitsLt bound v && allLitsLt bound b
  | .matchValue s arms => allLitsLt bound s && allLitsLtArms bound arms

def allLitsLtList (bound : Nat) : List Expr → Bool
  | [] => true
  | x :: xs => allLitsLt bound x && allLitsLtList bound xs

def allLitsLtArms (bound : Nat) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => allLitsLt bound b && allLitsLtArms bound rest

end

mutual

/-- Every argument expression passed to `u32_of_field` has all literals `< natLimit` (`2^56`),
and every argument expression passed to `UInt32::from_field` has all literals `< U32.base` (`2^32`). -/
def literalsBounded : Expr → Bool
  | .call nm (some []) [x] =>
    if nm == "u32_of_field" || nm == "Prog::u32_of_field" then
      allLitsLt natLimit x && literalsBounded x
    else if nm == "UInt32::from_field" then
      allLitsLt U32.base x && literalsBounded x
    else literalsBounded x
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => literalsBoundedList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => literalsBounded x
  | .binary _ l r => literalsBounded l && literalsBounded r
  | .letValue _ v b => literalsBounded v && literalsBounded b
  | .matchValue s arms => literalsBounded s && literalsBoundedArms arms
  | .literal _ | .var _ | .global .. => true

def literalsBoundedList : List Expr → Bool
  | [] => true
  | x :: xs => literalsBounded x && literalsBoundedList xs

def literalsBoundedArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => literalsBounded b && literalsBoundedArms rest

end

theorem literalsBoundedList_iff {xs : List Expr} :
    literalsBoundedList xs = true ↔ ∀ x ∈ xs, literalsBounded x = true := by
  induction xs with
  | nil => simp [literalsBoundedList]
  | cons x tl ih => simp [literalsBoundedList, ih]

theorem literalsBoundedArms_iff {arms : List (Pat × Expr)} :
    literalsBoundedArms arms = true ↔ ∀ a ∈ arms, literalsBounded a.2 = true := by
  induction arms with
  | nil => simp [literalsBoundedArms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp [literalsBoundedArms, ih]

theorem literalsBounded_call_args {nm : String} {ts : Option (List Lower.Ty)} {xs : List Expr}
    (h : literalsBounded (.call nm ts xs) = true) : literalsBoundedList xs = true := by
  cases ts with
  | none => exact h
  | some t =>
    cases t with
    | cons _ _ => exact h
    | nil =>
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | cons _ _ => exact h
        | nil =>
          simp only [literalsBounded] at h
          split at h
          · simp only [Bool.and_eq_true] at h; simp [literalsBoundedList, h.2]
          · split at h
            · simp only [Bool.and_eq_true] at h; simp [literalsBoundedList, h.2]
            · simp [literalsBoundedList, h]

end IxCC.AiurBackend.Peephole
