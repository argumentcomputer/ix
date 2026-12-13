import IxCCAiur.Compression.Refine.StarkVerifier.BatchLeaves
import IxCCAiur.Compression.RowBudgetSpec
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.Rows
import IxVM_A_Refinement.Lib.Words
import IxVM_A_Refinement.Lib.WordSub
import IxVM_A_Refinement.Lib.WordHints
import IxVM_A_Refinement.Nat.WordMul

/-! # Word and field library functions in the aggregator's world (`Refine.StarkVerifier.BoundsLib`)

The batch bounds of `StarkVerifier` compute with the library's `UInt64`, `UInt32`, `UInt8` and
`Fields` functions. The aggregator and IxVM include the same library: `libNames` lists the
functions and maps these reach, `lib_agree` checks by evaluation that they are the same in both
programs (`MultiStarkSource.Transfer.agree_of_sourceAgree`), so every derivation of one of them in
the aggregator's world `W` is one in IxVM's world, where `IxVM.Refinement.Lib` and
`IxVM.Refinement.NatLib` specify them.

The specifications are restated over the mirror's words: a word `u64V x` of eight checked bytes
is IxVM's `u64Value` of its value `WireBridge.u64Val x` (`u64V_eq_u64Value`), and a word result
`u64Value n` is `u64V (u64BytesOfNat n)` (`u64Value_eq_u64V`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open MultiStarkSource.Transfer
open IxVM.Refinement.TagN (u64Value)

/-! ## Words -/

/-- The value of a mirror word. -/
abbrev u64Nat (x : U64Bytes) : Nat := WireBridge.u64Val x

theorem u64Nat_lt {x : U64Bytes} (hx : U64Ok x) : u64Nat x < 2 ^ 64 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [u64Nat, WireBridge.u64Val]
  omega

/-- A word of eight checked bytes is IxVM's word of its value. -/
theorem u64V_eq_u64Value {x : U64Bytes} (hx : U64Ok x) :
    u64V x = u64Value (u64Nat x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64V, natV, u64Value, u64Nat, WireBridge.u64Val, Value.tuple.injEq,
    List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

theorem u64Ok_ofNat (n : Nat) : U64Ok (u64BytesOfNat n) := by
  simp only [U64Ok, u64BytesOfNat, StarkWire.byteOf_eq]
  omega

theorem u64Nat_ofNat {n : Nat} (hn : n < 2 ^ 64) : u64Nat (u64BytesOfNat n) = n := by
  simp only [u64Nat, WireBridge.u64Val, u64BytesOfNat, StarkWire.byteOf_eq]
  omega

/-- IxVM's word of a value below `2^64` is the mirror word of its bytes. -/
theorem u64Value_eq_u64V {n : Nat} (hn : n < 2 ^ 64) :
    u64Value n = u64V (u64BytesOfNat n) := by
  rw [u64V_eq_u64Value (u64Ok_ofNat n), u64Nat_ofNat hn]

theorem u64Value_mod (k : Nat) :
    u64Value (k % 18446744073709551616) = u64V (u64BytesOfNat (k % 18446744073709551616)) :=
  u64Value_eq_u64V (Nat.mod_lt _ (by decide))

/-- The bytes of a mirror word of eight checked bytes. -/
theorem u64BytesOfNat_u64Nat {x : U64Bytes} (hx : U64Ok x) : u64BytesOfNat (u64Nat x) = x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64BytesOfNat, StarkWire.byteOf_eq, u64Nat, WireBridge.u64Val, U64Bytes.mk.injEq]
  omega

theorem repU64_of_ok (h : Heap F) {x : U64Bytes} (hx : U64Ok x) :
    Aiur.Library.RepU64 h (UInt64.ofNatLT (u64Nat x) (u64Nat_lt hx)) (u64V x) := by
  rw [u64V_eq_u64Value hx]
  exact IxVM.Refinement.Lib.repU64_ofNatLT h (u64Nat_lt hx)

/-! ## The library in IxVM's world -/

/-- The library functions and maps the batch bounds reach. -/
def libNames : List String :=
  multistark_closure% "UInt64::add" ++ multistark_closure% "UInt64::mul" ++
  multistark_closure% "UInt64::sub_with_borrow" ++ multistark_closure% "UInt64::is_zero" ++
  multistark_closure% "UInt64::eq" ++ multistark_closure% "UInt64::from_field" ++
  multistark_closure% "UInt32::less_than_fields" ++ multistark_closure% "UInt8::less_than" ++
  multistark_closure% "Fields::is_zero" ++ multistark_closure% "UInt8::to_field"

/-- **The aggregator's world and IxVM's agree on the word library.** -/
theorem lib_agree : Agree W IxVM_A.source.world (· ∈ libNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

theorem toIxVM {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} (hn : name ∈ libNames) (ev : EvalFn W name args h r h') :
    ∃ cs, ObsFn IxVM_A.source.world name args h r h' cs :=
  (EvalFn.transfer lib_agree ev hn).observe

/-! ## Specifications in the aggregator's world -/

/-- **`UInt64::add`** on two mirror words: the sum modulo `2^64` and the carry. -/
theorem u64_add {a b : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (hb : U64Ok b) (ev : EvalFn W "UInt64::add" [u64V a, u64V b] h r h') :
    r = .tuple [u64V (u64BytesOfNat ((u64Nat a + u64Nat b) % 2 ^ 64)),
      natV ((u64Nat a + u64Nat b) / 2 ^ 64)] ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨rfl, rfl⟩ := IxVM.Refinement.Lib.u64_add_spec (repU64_of_ok h ha) (repU64_of_ok h hb) ob
  simp only [UInt64.toNat_ofNatLT, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  rw [u64Value_mod]
  simp

/-- **`UInt64::mul`** on two mirror words: the low and high words of the product. -/
theorem u64_mul {a b : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (hb : U64Ok b) (ev : EvalFn W "UInt64::mul" [u64V a, u64V b] h r h') :
    r = .tuple [u64V (u64BytesOfNat (u64Nat a * u64Nat b % 2 ^ 64)),
      u64V (u64BytesOfNat (u64Nat a * u64Nat b / 2 ^ 64))] ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨rfl, rfl⟩ :=
    IxVM.Refinement.NatLib.u64_mul_spec (repU64_of_ok h ha) (repU64_of_ok h hb) ob
  simp only [UInt64.toNat_ofNatLT, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  have hlt : u64Nat a * u64Nat b / 18446744073709551616 < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' (u64Nat_lt ha) (u64Nat_lt hb)
    omega
  rw [u64Value_mod, u64Value_eq_u64V hlt]
  simp

/-- **`UInt64::sub_with_borrow`** on two mirror words: the difference modulo `2^64` and the
borrow, `1` exactly when the second is larger. -/
theorem u64_sub_with_borrow {a b : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (hb : U64Ok b) (ev : EvalFn W "UInt64::sub_with_borrow" [u64V a, u64V b] h r h') :
    r = .tuple [u64V (u64BytesOfNat ((u64Nat a + 2 ^ 64 - u64Nat b) % 2 ^ 64)),
      .field (if u64Nat a < u64Nat b then 1 else 0)] ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨rfl, rfl⟩ :=
    IxVM.Refinement.Lib.u64_sub_with_borrow_spec (repU64_of_ok h ha) (repU64_of_ok h hb) ob
  simp only [UInt64.toNat_ofNatLT, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  rw [u64Value_mod]
  simp

/-- **`UInt64::is_zero`** on a mirror word. -/
theorem u64_is_zero {a : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (ev : EvalFn W "UInt64::is_zero" [u64V a] h r h') :
    r = .field (if u64Nat a = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  have := IxVM.Refinement.Lib.u64_is_zero_spec (repU64_of_ok h ha) ob
  simpa only [UInt64.toNat_ofNatLT] using this

/-- **`UInt64::eq`** on two mirror words. -/
theorem u64_eq {a b : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (hb : U64Ok b) (ev : EvalFn W "UInt64::eq" [u64V a, u64V b] h r h') :
    r = .field (if u64Nat a = u64Nat b then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  have := IxVM.Refinement.Lib.u64_eq_spec (repU64_of_ok h ha) (repU64_of_ok h hb) ob
  simpa only [UInt64.toNat_ofNatLT] using this

/-- Two mirror words of checked bytes are equal exactly when their values are. -/
theorem u64Nat_inj {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) :
    u64Nat a = u64Nat b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [← u64BytesOfNat_u64Nat ha, ← u64BytesOfNat_u64Nat hb, e]

/-- **`UInt64::from_field`**: a derivation exists only below `2^56`, and returns the canonical
word of the field element. -/
theorem u64_from_field {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::from_field" [.field x] h r h') :
    x.val < 2 ^ 56 ∧ r = u64V (u64BytesOfNat x.val) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨n, hn, hx, rfl, rfl⟩ := IxVM.Refinement.Lib.u64_from_field_spec ob
  have hxn : x.val = n := by
    have e := Value.field.inj hx
    subst e
    exact ZMod.val_cast_of_lt (Nat.lt_of_lt_of_le hn (by decide))
  subst hxn
  exact ⟨hn, u64Value_eq_u64V (by omega), rfl⟩

/-- **`UInt32::less_than_fields`**: both arguments below `2^32`, and `1` exactly when the
first is smaller. -/
theorem less_than_fields {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::less_than_fields" [.field a, .field b] h r h') :
    a.val < 2 ^ 32 ∧ b.val < 2 ^ 32 ∧ r = .field (if a.val < b.val then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨a', b', ha, hb, h1, h2, rfl, rfl⟩ := IxVM.Refinement.Lib.less_than_fields_spec ob
  cases Value.field.inj ha
  cases Value.field.inj hb
  exact ⟨h1, h2, rfl, rfl⟩

/-- **`UInt8::less_than`** on two bytes. -/
theorem u8_less_than {a b : Nat} (ha : a < 256) (hb : b < 256) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "UInt8::less_than" [natV a, natV b] h r h') :
    r = natV (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Deserialize.u8LessThan_refines ha hb ob.erase

/-- **`Fields::is_zero`**. -/
theorem fields_is_zero {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field a] h r h') :
    r = .field (if a = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Lib.is_zero_field ob

/-- **`UInt8::to_field`** returns its argument. -/
theorem u8_to_field {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Lib.u8_to_field_spec ob

end Refine.StarkVerifier
