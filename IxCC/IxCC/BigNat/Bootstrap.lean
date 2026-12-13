import IxCC.BigNat.Proof
import IxCC.Src.Load
import IxCC.Src.Table.Word
import IxCC.Lam.Syntax
import IxCC.Lir.Syntax
import IxCC.Rt.Layout
import Lean.Data.Json
import Std.Data.HashMap

/-! # `BigNat` Word Equations, Grounding Seeds & Equations Sidecar Conversion (`IxCC.BigNat.Bootstrap`)

1. **Five syntactic `LimbOps` word equation theorems** (`clz64_eqn`, `mulWide64_eqn`,
   `divWide64_eqn`, `addCarry64_eqn`, `subBorrow64_eqn`) matching `IxCC.Src.Table.limbEqnType`
   term-for-term (`Nat.add`, `Nat.mod`, raw `nat_lit` sizes, no notation), proved
   strictly under `[propext, Quot.sound]`.
2. **Pure-Lean grounding seed theorems** (`groundingSeedNames`): `Bool` / `List` / `Array`
   equations and the `IxCC.BigNat` operation specifications against `Nat`.
3. **Named `.ixe` resolution and equations sidecar conversion:** `extractNamedMap` decodes the
   §4/§5 name table of a named `.ixe` envelope, and `convertIxEquations` turns an
   `ix/compile-equations/2` sidecar into an address-resolved `ixcc/k1-equations/1` sidecar.

## References

* `IxCC/IxCC/Src/Table/Word.lean` (`limbEqnType`, `checkLimb`).
-/

set_option autoImplicit false

namespace IxCC.BigNat.Bootstrap

open Lean System
open IxCC.BigNat
open IxCC.Ixon
open IxCC.Src

/-! ## Five Exact `LimbOps` Word Equation Theorems (`Src.Table.limbEqnType`)

Each statement matches `IxCC.Src.Table.limbEqnType` syntactically (applied `Nat.*`
constants, raw `nat_lit 18446744073709551616`, explicit `@Prod.mk` and `@cond`),
so `Src.Table.checkLimb` accepts them directly in any frozen `BigNat` closure. -/

/-- Exact syntactic word equation for `IxCC.BigNat.clz64` (`Src.Table.limbEqnType .clz64`). -/
theorem clz64_eqn (x : Nat) :
    IxCC.BigNat.clz64 (UInt64.ofNat x) =
      UInt64.ofNat
        (@cond Nat
          (Nat.beq (Nat.mod x (nat_lit 18446744073709551616)) (nat_lit 0))
          (nat_lit 64)
          (Nat.sub (nat_lit 63) (Nat.log2 (Nat.mod x (nat_lit 18446744073709551616))))) := by
  rw [IxCC.BigNat.clz64_eq_nat]
  have hmod : (UInt64.ofNat x).toNat = x % 18446744073709551616 := UInt64.toNat_ofNat'
  by_cases hz : x % 18446744073709551616 = 0
  · have hu : UInt64.ofNat x = 0 := UInt64.toNat_inj.mp (by rw [hmod, hz]; rfl)
    have hbeq : Nat.beq (Nat.mod x (nat_lit 18446744073709551616)) (nat_lit 0) = true :=
      Nat.beq_eq.mpr hz
    simp only [hu, beq_self_eq_true, ↓reduceIte, hbeq, Bool.cond_true]
    rfl
  · have hu : UInt64.ofNat x ≠ 0 := by
      intro h0
      have := congrArg UInt64.toNat h0
      rw [hmod] at this
      exact hz this
    have hub : (UInt64.ofNat x == 0) = false := beq_false_of_ne hu
    have hbeq : Nat.beq (Nat.mod x (nat_lit 18446744073709551616)) (nat_lit 0) = false := by
      cases hc : Nat.beq (Nat.mod x (nat_lit 18446744073709551616)) (nat_lit 0)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) hz
    simp only [hub, Bool.false_eq_true, ↓reduceIte, hbeq, Bool.cond_false, hmod]
    rfl

/-- Exact syntactic word equation for `IxCC.BigNat.mulWide64` (`Src.Table.limbEqnType .mulWide64`). -/
theorem mulWide64_eqn (x y : Nat) :
    IxCC.BigNat.mulWide64 (UInt64.ofNat x) (UInt64.ofNat y) =
      @Prod.mk UInt64 UInt64
        (UInt64.ofNat (Nat.mod (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
          (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)))
        (UInt64.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
          (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616))) := by
  rw [IxCC.BigNat.mulWide64_eq_nat]
  simp only [UInt64.toNat_ofNat']
  rfl

/-- Exact syntactic word equation for `IxCC.BigNat.divWide64` (`Src.Table.limbEqnType .divWide64`). -/
theorem divWide64_eqn (hi lo d : Nat)
    (h : Nat.le (Nat.succ (Nat.mod hi (nat_lit 18446744073709551616)))
      (Nat.mod d (nat_lit 18446744073709551616))) :
    IxCC.BigNat.divWide64 (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
      @Prod.mk UInt64 UInt64
        (UInt64.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
          (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
          (Nat.mod d (nat_lit 18446744073709551616))))
        (UInt64.ofNat (Nat.mod (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
          (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
          (Nat.mod d (nat_lit 18446744073709551616)))) := by
  refine (IxCC.BigNat.divWide64_eq_nat _ _ _ h).trans ?_
  simp only [UInt64.toNat_ofNat']
  rfl

/-- Exact syntactic word equation for `IxCC.BigNat.addCarry64` (`Src.Table.limbEqnType .addCarry64`). -/
theorem addCarry64_eqn (x y : Nat) (c : Bool) :
    IxCC.BigNat.addCarry64 (UInt64.ofNat x) (UInt64.ofNat y) c =
      @Prod.mk UInt64 Bool
        (UInt64.ofNat (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
          (Nat.mod y (nat_lit 18446744073709551616))) (Bool.toNat c)))
        (Nat.ble (nat_lit 18446744073709551616)
          (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
            (Nat.mod y (nat_lit 18446744073709551616))) (Bool.toNat c))) := by
  rw [IxCC.BigNat.addCarry64_eq_nat]
  simp only [UInt64.toNat_ofNat']
  congr 1
  by_cases h : (2 ^ 64 : Nat) ≤ x % 18446744073709551616 + y % 18446744073709551616 + c.toNat
  · have hble : Nat.ble (nat_lit 18446744073709551616)
        (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
          (Nat.mod y (nat_lit 18446744073709551616))) (Bool.toNat c)) = true :=
      Nat.ble_eq.mpr h
    rw [hble]
    exact decide_eq_true h
  · have hble : Nat.ble (nat_lit 18446744073709551616)
        (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
          (Nat.mod y (nat_lit 18446744073709551616))) (Bool.toNat c)) = false := by
      cases hb : Nat.ble (nat_lit 18446744073709551616)
          (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
            (Nat.mod y (nat_lit 18446744073709551616))) (Bool.toNat c))
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hble]
    exact decide_eq_false h

/-- Exact syntactic word equation for `IxCC.BigNat.subBorrow64` (`Src.Table.limbEqnType .subBorrow64`). -/
theorem subBorrow64_eqn (x y : Nat) (c : Bool) :
    IxCC.BigNat.subBorrow64 (UInt64.ofNat x) (UInt64.ofNat y) c =
      @Prod.mk UInt64 Bool
        (UInt64.ofNat
          (@cond Nat
            (Nat.ble (Nat.succ (Nat.mod x (nat_lit 18446744073709551616)))
              (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c)))
            (Nat.sub (Nat.add (nat_lit 18446744073709551616) (Nat.mod x (nat_lit 18446744073709551616)))
              (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c)))
            (Nat.sub (Nat.mod x (nat_lit 18446744073709551616))
              (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c)))))
        (Nat.ble (Nat.succ (Nat.mod x (nat_lit 18446744073709551616)))
          (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c))) := by
  rw [IxCC.BigNat.subBorrow64_eq_nat]
  simp only [UInt64.toNat_ofNat']
  by_cases h : x % 18446744073709551616 < y % 18446744073709551616 + c.toNat
  · have hble : Nat.ble (Nat.succ (Nat.mod x (nat_lit 18446744073709551616)))
        (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c)) = true :=
      Nat.ble_eq.mpr h
    simp only [h, ↓reduceIte, decide_true, hble, Bool.cond_true]
    rfl
  · have hble : Nat.ble (Nat.succ (Nat.mod x (nat_lit 18446744073709551616)))
        (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c)) = false := by
      cases hb : Nat.ble (Nat.succ (Nat.mod x (nat_lit 18446744073709551616)))
          (Nat.add (Nat.mod y (nat_lit 18446744073709551616)) (Bool.toNat c))
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    simp only [h, ↓reduceIte, decide_false, hble, Bool.cond_false]
    rfl

/-! ## Pure-Lean Grounding Seed Theorems (`LimbWord`, `ArrayFire`, `BigNatBridge`)

Exact kernel-syntax statements (no notation / typeclass wrappers) for:
* `LimbWord`: `Bool.toNat`, `cond`, `Nat.log2` equations
* `ArrayFire` / `BigNatBridge`: `Bool.true ≠ Bool.false`, `List.rec` identity (`list_id_eq`),
  13 universe-0 `List` op equations, 7 1-level-polymorphic `Array` equations (all 7 F6a ops
  including `Array.set`), and Layer-1 `BigNat` arithmetic/comparison correctness specs.

All proved strictly under standard axioms `[propext, Classical.choice, Quot.sound]`. -/

theorem boolToNat_false : @Eq Nat (Bool.toNat false) (nat_lit 0) := rfl
theorem boolToNat_true : @Eq Nat (Bool.toNat true) (nat_lit 1) := rfl
theorem condNat_true (a b : Nat) : @Eq Nat (@cond Nat true a b) a := rfl
theorem condNat_false (a b : Nat) : @Eq Nat (@cond Nat false a b) b := rfl

theorem natLog2_eqn (n : Nat) :
    @Eq Nat (Nat.log2 n)
      (@cond Nat (Nat.ble (nat_lit 2) n)
        (Nat.succ (Nat.log2 (Nat.div n (nat_lit 2))))
        (nat_lit 0)) := by
  by_cases h : 2 ≤ n
  · have hble : Nat.ble (nat_lit 2) n = true := Nat.ble_eq.mpr h
    rw [hble, Bool.cond_true, Nat.log2_def]
    simp [h]; rfl
  · have hble : Nat.ble (nat_lit 2) n = false := by
      cases hc : Nat.ble (nat_lit 2) n
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) h
    rw [hble, Bool.cond_false, Nat.log2_def]
    simp [h]

theorem bool_true_ne_false : @Eq Bool Bool.true Bool.false → False := Bool.noConfusion

theorem list_id_eq (α : Type) (xs : List α) :
    @Eq (List α)
      (@List.rec.{1, 0} α (fun _ => List α) (@List.nil α)
        (fun h _ ih => @List.cons α h ih) xs)
      xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => exact congrArg (List.cons h) ih

theorem list_length_nil (α : Type) :
    @Eq Nat (@List.length α (@List.nil α)) (nat_lit 0) := rfl

theorem list_length_cons (α : Type) (x : α) (xs : List α) :
    @Eq Nat (@List.length α (@List.cons α x xs)) (Nat.succ (@List.length α xs)) := rfl

theorem list_concat_nil (α : Type) (v : α) :
    @Eq (List α) (@List.concat α (@List.nil α) v) (@List.cons α v (@List.nil α)) := rfl

theorem list_concat_cons (α : Type) (x : α) (xs : List α) (v : α) :
    @Eq (List α) (@List.concat α (@List.cons α x xs) v)
      (@List.cons α x (@List.concat α xs v)) := rfl

theorem list_dropLast_nil (α : Type) :
    @Eq (List α) (@List.dropLast α (@List.nil α)) (@List.nil α) := rfl

theorem list_dropLast_single (α : Type) (x : α) :
    @Eq (List α) (@List.dropLast α (@List.cons α x (@List.nil α))) (@List.nil α) := rfl

theorem list_dropLast_cons2 (α : Type) (x y : α) (xs : List α) :
    @Eq (List α) (@List.dropLast α (@List.cons α x (@List.cons α y xs)))
      (@List.cons α x (@List.dropLast α (@List.cons α y xs))) := rfl

theorem list_set_nil (α : Type) (i : Nat) (v : α) :
    @Eq (List α) (@List.set α (@List.nil α) i v) (@List.nil α) := rfl

theorem list_set_zero (α : Type) (x : α) (xs : List α) (v : α) :
    @Eq (List α) (@List.set α (@List.cons α x xs) (nat_lit 0) v) (@List.cons α v xs) := rfl

theorem list_set_succ (α : Type) (x : α) (xs : List α) (i : Nat) (v : α) :
    @Eq (List α) (@List.set α (@List.cons α x xs) (Nat.succ i) v)
      (@List.cons α x (@List.set α xs i v)) := rfl

theorem list_getD_nil (α : Type) (i : Nat) (d : α) :
    @Eq α (@List.getD α (@List.nil α) i d) d := by
  simp [List.getD]

theorem list_getD_zero (α : Type) (x : α) (xs : List α) (d : α) :
    @Eq α (@List.getD α (@List.cons α x xs) (nat_lit 0) d) x := by
  simp [List.getD]

theorem list_getD_succ (α : Type) (x : α) (xs : List α) (i : Nat) (d : α) :
    @Eq α (@List.getD α (@List.cons α x xs) (Nat.succ i) d) (@List.getD α xs i d) := by
  simp [List.getD]

theorem array_emptyWithCapacity_eqn.{u} (α : Type u) (c : Nat) :
    @Eq (List α) (@Array.toList α (@Array.emptyWithCapacity α c)) (@List.nil α) := rfl

theorem array_size_eqn.{u} (α : Type u) (a : Array α) :
    @Eq Nat (@Array.size α a) (@List.length α (@Array.toList α a)) := rfl

theorem array_push_eqn.{u} (α : Type u) (a : Array α) (v : α) :
    @Eq (List α) (@Array.toList α (@Array.push α a v))
      (@List.concat α (@Array.toList α a) v) := by
  cases a; simp

theorem array_pop_eqn.{u} (α : Type u) (a : Array α) :
    @Eq (List α) (@Array.toList α (@Array.pop α a))
      (@List.dropLast α (@Array.toList α a)) := by
  cases a; simp

theorem array_setIfInBounds_eqn.{u} (α : Type u) (a : Array α) (i : Nat) (v : α) :
    @Eq (List α) (@Array.toList α (@Array.setIfInBounds α a i v))
      (@List.set α (@Array.toList α a) i v) := by
  cases a with
  | mk l =>
    simp only [Array.setIfInBounds, Array.size]
    split
    · rfl
    · exact (List.set_eq_of_length_le (by dsimp only at *; omega)).symm

theorem array_getD_eqn.{u} (α : Type u) (a : Array α) (i : Nat) (d : α) :
    @Eq α (@Array.getD α a i d) (@List.getD α (@Array.toList α a) i d) := by
  cases a with
  | mk l =>
    simp only [Array.getD, List.getD, Array.size]
    split
    · rename_i h; simp [List.getElem?_eq_getElem h]
    · rename_i h; simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem array_set_eqn.{u} (α : Type u) (a : Array α) (i : Nat) (v : α)
    (h : autoParam (i < a.size) Array.set._auto_1) :
    @Eq (List α) (@Array.toList α (@Array.set α a i v h))
      (@List.set α (@Array.toList α a) i v) := by
  cases a; rfl

theorem bignat_add_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.add a b))
      (Nat.add (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_add a b

theorem bignat_mul_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.mul a b))
      (Nat.mul (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_mul a b

theorem bignat_div_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.div a b))
      (Nat.div (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_div a b

theorem bignat_mod_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.mod a b))
      (Nat.mod (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_mod a b

theorem bignat_sub_spec (a b : Array UInt64) (ha : IxCC.BigNat.WF a) (hb : IxCC.BigNat.WF b) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.sub a b))
      (Nat.sub (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_sub ha hb

theorem bignat_land_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.land a b))
      (Nat.land (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_land a b

theorem bignat_lor_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.lor a b))
      (Nat.lor (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_lor a b

theorem bignat_xor_spec (a b : Array UInt64) :
    @Eq Nat (IxCC.BigNat.toNat (IxCC.BigNat.xor a b))
      (Nat.xor (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) :=
  IxCC.BigNat.toNat_xor a b

/-- Normalized `BigNat` equality wrapper (unconditional for `BigNatCmpThmStored`). -/
def bignatBeqNorm (a b : Array UInt64) : Bool :=
  IxCC.BigNat.beq (IxCC.BigNat.normalize a) (IxCC.BigNat.normalize b)

/-- Normalized `BigNat` `≤` wrapper (unconditional for `BigNatCmpThmStored`). -/
def bignatBleNorm (a b : Array UInt64) : Bool :=
  IxCC.BigNat.ble (IxCC.BigNat.normalize a) (IxCC.BigNat.normalize b)

theorem bignat_beq_spec (a b : Array UInt64) :
    @Eq Bool (bignatBeqNorm a b)
      (Nat.beq (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) := by
  unfold bignatBeqNorm
  rw [IxCC.BigNat.beq_spec (IxCC.BigNat.wf_normalize a) (IxCC.BigNat.wf_normalize b),
    IxCC.BigNat.toNat_normalize, IxCC.BigNat.toNat_normalize]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

theorem bignat_ble_spec (a b : Array UInt64) :
    @Eq Bool (bignatBleNorm a b)
      (Nat.ble (IxCC.BigNat.toNat a) (IxCC.BigNat.toNat b)) := by
  unfold bignatBleNorm
  rw [IxCC.BigNat.ble_spec (IxCC.BigNat.wf_normalize a) (IxCC.BigNat.wf_normalize b),
    IxCC.BigNat.toNat_normalize, IxCC.BigNat.toNat_normalize]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

/-- All pure-Lean grounding seed theorem names. -/
def groundingSeedNames : List String :=
  [ "IxCC.BigNat.Bootstrap.clz64_eqn"
  , "IxCC.BigNat.Bootstrap.mulWide64_eqn"
  , "IxCC.BigNat.Bootstrap.divWide64_eqn"
  , "IxCC.BigNat.Bootstrap.addCarry64_eqn"
  , "IxCC.BigNat.Bootstrap.subBorrow64_eqn"
  , "IxCC.BigNat.Bootstrap.boolToNat_false"
  , "IxCC.BigNat.Bootstrap.boolToNat_true"
  , "IxCC.BigNat.Bootstrap.condNat_true"
  , "IxCC.BigNat.Bootstrap.condNat_false"
  , "IxCC.BigNat.Bootstrap.natLog2_eqn"
  , "IxCC.BigNat.Bootstrap.bool_true_ne_false"
  , "IxCC.BigNat.Bootstrap.list_id_eq"
  , "IxCC.BigNat.Bootstrap.list_length_nil"
  , "IxCC.BigNat.Bootstrap.list_length_cons"
  , "IxCC.BigNat.Bootstrap.list_concat_nil"
  , "IxCC.BigNat.Bootstrap.list_concat_cons"
  , "IxCC.BigNat.Bootstrap.list_dropLast_nil"
  , "IxCC.BigNat.Bootstrap.list_dropLast_single"
  , "IxCC.BigNat.Bootstrap.list_dropLast_cons2"
  , "IxCC.BigNat.Bootstrap.list_set_nil"
  , "IxCC.BigNat.Bootstrap.list_set_zero"
  , "IxCC.BigNat.Bootstrap.list_set_succ"
  , "IxCC.BigNat.Bootstrap.list_getD_nil"
  , "IxCC.BigNat.Bootstrap.list_getD_zero"
  , "IxCC.BigNat.Bootstrap.list_getD_succ"
  , "IxCC.BigNat.Bootstrap.array_emptyWithCapacity_eqn"
  , "IxCC.BigNat.Bootstrap.array_size_eqn"
  , "IxCC.BigNat.Bootstrap.array_push_eqn"
  , "IxCC.BigNat.Bootstrap.array_pop_eqn"
  , "IxCC.BigNat.Bootstrap.array_setIfInBounds_eqn"
  , "IxCC.BigNat.Bootstrap.array_getD_eqn"
  , "IxCC.BigNat.Bootstrap.array_set_eqn"
  , "IxCC.BigNat.Bootstrap.bignat_add_spec"
  , "IxCC.BigNat.Bootstrap.bignat_mul_spec"
  , "IxCC.BigNat.Bootstrap.bignat_div_spec"
  , "IxCC.BigNat.Bootstrap.bignat_mod_spec"
  , "IxCC.BigNat.Bootstrap.bignat_sub_spec"
  , "IxCC.BigNat.Bootstrap.bignat_land_spec"
  , "IxCC.BigNat.Bootstrap.bignat_lor_spec"
  , "IxCC.BigNat.Bootstrap.bignat_xor_spec"
  , "IxCC.BigNat.Bootstrap.bignat_beq_spec"
  , "IxCC.BigNat.Bootstrap.bignat_ble_spec"
  ]

/-! ## Named `.ixe` Resolution & Equations Sidecar Conversion -/

/-- Hex encoding of raw bytes (lowercase). -/
private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty (2 * bs.size)
  for i in [:bs.size] do
    let b := bs[i]!.toNat
    cs := cs.push (hexDigit (b / 16))
    cs := cs.push (hexDigit (b % 16))
  return String.ofList cs.toList

private def fromHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexToBytes? (s : String) : Option ByteArray :=
  go s.toList ByteArray.empty
where
  go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | h :: l :: rest, acc => do
      let hi ← fromHexDigit h
      let lo ← fromHexDigit l
      go rest (acc.push (UInt8.ofNat (16 * hi + lo)))
    | [_], _ => none

def hexToAddr? (s : String) : Option Ixon.Address := do
  let bs ← hexToBytes? s
  if h : bs.size = 32 then some ⟨bs, h⟩ else none

private def addrBytesLt (a b : Ixon.Address) : Bool := Id.run do
  let n := min a.hash.size b.hash.size
  for i in [:n] do
    let x := a.hash.get! i
    let y := b.hash.get! i
    if x != y then return x < y
  return a.hash.size < b.hash.size

private def natFromBytesLE (bs : ByteArray) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  for i in [:bs.size] do
    acc := acc ||| ((bs.get! i).toNat <<< shift)
    shift := shift + 8
  return acc

/-- Decode Section 4 (names) and Section 5 (named → §2 constant rank) directly from a named
`.ixe` envelope in memory (< 5ms, zero `ix addr-of` subprocess spawns). -/
def extractNamedMap (bytes : ByteArray) : Except String (Std.HashMap String String) := do
  let env ← Ixon.V3.decodeAnonymousEnv bytes
  let constOrder : Array Ixon.Address :=
    (env.consts.toArray.map (·.1)).qsort addrBytesLt
  let parseMeta : _root_.Ixon.GetM (Std.HashMap String String) := do
    let numNames := (← _root_.Ixon.getTagN 0).value.toNat
    let mut namesLookup : Std.HashMap ByteArray String := {}
    let mut nameRev : Array String := Array.mkEmpty numNames
    for _ in [:numNames] do
      let addrBytes ← _root_.Ixon.getBytes 32
      let tag ← _root_.Ixon.getU8
      let nm ← match tag with
        | 0 => pure ""
        | 1 =>
          let pBytes ← _root_.Ixon.getBytes 32
          let len := (← _root_.Ixon.getTagN 0).value.toNat
          let sBytes ← _root_.Ixon.getBytes len
          let some s := String.fromUTF8? sBytes | throw "§4 invalid UTF-8 name"
          let parent := namesLookup.getD pBytes ""
          pure (if parent.isEmpty then s else s!"{parent}.{s}")
        | 2 =>
          let pBytes ← _root_.Ixon.getBytes 32
          let len := (← _root_.Ixon.getTagN 0).value.toNat
          let nBytes ← _root_.Ixon.getBytes len
          let n := natFromBytesLE nBytes
          let parent := namesLookup.getD pBytes ""
          pure (if parent.isEmpty then toString n else s!"{parent}.{n}")
        | t => throw s!"§4 invalid name component tag {t}"
      nameRev := nameRev.push nm
      namesLookup := namesLookup.insert addrBytes nm
    let numNamed := (← _root_.Ixon.getTagN 0).value.toNat
    let mut out : Std.HashMap String String := Std.HashMap.emptyWithCapacity numNamed
    for _ in [:numNamed] do
      let nameIdx := (← _root_.Ixon.getTagN 0).value.toNat
      let constRank := (← _root_.Ixon.getTagN 0).value.toNat
      let _hint ← _root_.Ixon.getTagN 0
      let metaLen := (← _root_.Ixon.getTagN 0).value.toNat
      let _skip ← _root_.Ixon.getBytes metaLen
      if let (some nm, some addr) := (nameRev[nameIdx]?, constOrder[constRank]?) then
        out := out.insert nm (bytesToHex addr.hash)
    return out
  match parseMeta.run { bytes := env.metadata, idx := 0 } with
  | .ok m _ => .ok m
  | .error e _ => .error s!"extractNamedMap: {e}"

/-- Convert an `ix/compile-equations/2` JSON sidecar into an address-resolved
`ixcc/k1-equations/1` JSON sidecar using `namedMap` from `extractNamedMap`. -/
def convertIxEquations (sourceName : String) (rootNames : List String)
    (namedMap : Std.HashMap String String) (rawJson : Json) : Except String Json := do
  let fmt ← (rawJson.getObjValAs? String "format").mapError fun e =>
    s!"bootstrap: equations json missing format: {e}"
  unless fmt == "ix/compile-equations/2" do
    throw s!"bootstrap: unexpected ix equations format '{fmt}'"
  let eqArr ← (rawJson.getObjValAs? (Array Json) "equations").mapError fun e =>
    s!"bootstrap: equations json missing equations: {e}"
  let thmArr := match rawJson.getObjValAs? (Array Json) "theorems" with
    | .ok arr => arr
    | .error _ => #[]
  let resolve (nm : String) : Except String String :=
    match namedMap[nm]? with
    | some a => .ok a
    | none => .error s!"bootstrap: name '{nm}' absent from .ixe §5 table"
  let mut rootRows : Array Json := #[]
  for r in rootNames do
    let ra ← resolve r
    rootRows := rootRows.push (Json.mkObj [("name", .str r), ("address", .str ra)])
  let mut eqRows : Array Json := #[]
  for p in eqArr do
    let d ← (p.getObjValAs? String "definition").mapError (s!"bootstrap: eq missing definition: {·}")
    let e ← (p.getObjValAs? String "equation").mapError (s!"bootstrap: eq missing equation: {·}")
    let da ← resolve d
    let ea ← resolve e
    eqRows := eqRows.push (Json.mkObj [
      ("definition", .str d), ("definition_address", .str da),
      ("equation", .str e), ("equation_address", .str ea)
    ])
  let mut thmRows : Array Json := #[]
  for t in thmArr do
    let k ← (t.getObjValAs? String "kind").mapError (s!"bootstrap: thm missing kind: {·}")
    let s ← (t.getObjValAs? String "subject").mapError (s!"bootstrap: thm missing subject: {·}")
    let n ← (t.getObjValAs? String "theorem").mapError (s!"bootstrap: thm missing theorem: {·}")
    let sa ← resolve s
    let na ← resolve n
    thmRows := thmRows.push (Json.mkObj [
      ("kind", .str k), ("subject", .str s), ("subject_address", .str sa),
      ("theorem", .str n), ("theorem_address", .str na)
    ])
  let fields : List (String × Json) :=
    [ ("format", .str "ixcc/k1-equations/1")
    , ("source", .str sourceName)
    , ("roots", .arr rootRows)
    , ("equations", .arr eqRows) ] ++
    (if thmRows.isEmpty then [] else [("theorems", .arr thmRows)]) ++
    [ ("failures", .arr #[]) ]
  pure (Json.mkObj fields)

end IxCC.BigNat.Bootstrap
