import IxCCAiurZkml.Common
import Aiur.Library.List
import Aiur.Library.List.Correctness
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Primary ZK-ML Target #1: `INT8 → Int32` Exact Dot-Product AIR (`IxCCAiurZkml.Float.Int8Quire`)

Formal Aiur circuit and machine-checked soundness proof for exact signed `INT8 × INT8 → Int32`
dot products over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`:
- **Zero lookup tables**, **zero precommitted table rows** (`~2–3` cols/MAC on `dot_tile16`,
  `3` cols on `mac`, degree `2` everywhere).
- For any `K ≤ 2^17`, every signed product lies in `[-16256, 16384]` and the exact `ℤ`
  sum satisfies `|acc| ≤ 2^17 * 128^2 = 2^31 < (p - 1) / 2 = 2^63 - 2^31`, guaranteeing
  **zero modular wraparound** in Goldilocks and exact signed `Int32` decoding.
- `check_int8_range` provides a zero-lookup pure degree-2 signed 8-bit range check
  (`x = ∑_{i=0}^6 2^i b_i - 128 * b_7`, `b_i ∈ {0, 1}`) via hint channel `"int8.bits"`.
- `int8DotAir_sound` connects accepting Formal Aiur AIR traces (`Optimized.GenericArtifact`
  and `Optimized.ModulesArtifact`) directly to the associative, `K_TILE`-independent `ℤ` dot
  product (`int8DotZ_tiled_eq`, `int8DotPairsZ_perm`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Float.Int8Quire

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml

/-! ## Section 1: Pure Mathematical `INT8 → Int32` Specification -/

/-- Exact signed 8-bit integer range `[-128, 127]`. -/
def isInt8 (z : Int) : Prop := -128 ≤ z ∧ z ≤ 127

/-- Exact signed 32-bit integer range `[-2^31, 2^31 - 1]`. -/
def isInt32 (z : Int) : Prop := -(2147483648 : Int) ≤ z ∧ z ≤ 2147483647

/-- Maximum supported dot-product length `K ≤ 2^17` (`|acc| ≤ 2^17 * 128^2 = 2^31 < p / 2`). -/
abbrev maxK : Nat := 131072

/-- Exact mathematical `ℤ` dot product of two integer vectors. -/
def int8DotZ : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + int8DotZ xs ys
  | _, _ => 0

/-- Exact mathematical `ℤ` dot product over a list of `(a_i, b_i)` pairs. -/
def int8DotPairsZ : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + int8DotPairsZ rest

theorem int8DotZ_eq_pairs (xs ys : List Int) :
    int8DotZ xs ys = int8DotPairsZ (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => simp [int8DotZ, int8DotPairsZ]
  | cons x xs ih =>
    cases ys with
    | nil => simp [int8DotZ, int8DotPairsZ]
    | cons y ys => simp [int8DotZ, int8DotPairsZ, ih]

theorem int8DotZ_append {xs₁ xs₂ ys₁ ys₂ : List Int} (h : xs₁.length = ys₁.length) :
    int8DotZ (xs₁ ++ xs₂) (ys₁ ++ ys₂) = int8DotZ xs₁ ys₁ + int8DotZ xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil => simp [int8DotZ]
    | cons _ _ => simp at h
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil => simp at h
    | cons y ys₁ =>
      simp only [List.cons_append, int8DotZ, ih (by simpa using h)]
      ring

theorem int8DotPairsZ_perm {ps qs : List (Int × Int)} (hp : ps.Perm qs) :
    int8DotPairsZ ps = int8DotPairsZ qs := by
  induction hp with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨a, b⟩
    simp only [int8DotPairsZ, ih]
  | swap p₁ p₂ _ =>
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [int8DotPairsZ]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Tiled `ℤ` dot-product reduction for any tile width `tileSize > 0` (`K_TILE`-parameterized). -/
def int8DotZTiled (tileSize : Nat) (ht : 0 < tileSize) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs', y :: ys' =>
    int8DotZ ((x :: xs').take tileSize) ((y :: ys').take tileSize) +
      int8DotZTiled tileSize ht ((x :: xs').drop tileSize) ((y :: ys').drop tileSize)
termination_by xs _ => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Exact `K_TILE`-independence: tiled reduction agrees with `int8DotZ` for EVERY `tileSize > 0`. -/
theorem int8DotZ_tiled_eq (tileSize : Nat) (ht : 0 < tileSize) (xs ys : List Int)
    (hlen : xs.length = ys.length) :
    int8DotZTiled tileSize ht xs ys = int8DotZ xs ys := by
  suffices ∀ n xs ys, xs.length = n → xs.length = ys.length →
      int8DotZTiled tileSize ht xs ys = int8DotZ xs ys from
    this xs.length xs ys rfl hlen
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ys hxn hxy
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [int8DotZTiled, int8DotZ]
      | cons _ _ => simp at hxy
    | cons x xs' =>
      cases ys with
      | nil => simp at hxy
      | cons y ys' =>
        rw [int8DotZTiled.eq_def]
        dsimp only
        have hlen_take : ((x :: xs').take tileSize).length =
            ((y :: ys').take tileSize).length := by
          simp [List.length_take, hxy]
        have hlen_drop : ((x :: xs').drop tileSize).length < n := by
          simp only [List.length_drop, List.length_cons] at hxn ⊢
          omega
        have hxy_drop : ((x :: xs').drop tileSize).length =
            ((y :: ys').drop tileSize).length := by
          simp [List.length_drop, hxy]
        rw [ih _ hlen_drop _ _ rfl hxy_drop]
        rw [← int8DotZ_append hlen_take, List.take_append_drop, List.take_append_drop]

/-- Exact product bounds for two signed `INT8` values: `-16256 ≤ a * b ≤ 16384`. -/
theorem int8_prod_bounds {a b : Int} (ha : isInt8 a) (hb : isInt8 b) :
    -(16256 : Int) ≤ a * b ∧ a * b ≤ 16384 := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  constructor <;> nlinarith

/-- Exact magnitude bound on an `INT8 × INT8` dot product of length `K`. -/
theorem int8DotZ_bounds {xs ys : List Int} (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, isInt8 x) (hy : ∀ y ∈ ys, isInt8 y) :
    -((xs.length : Int) * 16256) ≤ int8DotZ xs ys ∧
      int8DotZ xs ys ≤ (xs.length : Int) * 16384 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [int8DotZ]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hprod := int8_prod_bounds (hx x (by simp)) (hy y (by simp))
      have hrest := ih (by simpa using hlen)
        (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb]))
      simp only [int8DotZ, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith

/-- For `K ≤ 2^17`, the exact `ℤ` dot product lies in `[-2^31, 2^31] ⊂ [-(p-1)/2, (p-1)/2]`,
so Goldilocks field arithmetic has ZERO modular wraparound. -/
theorem int8DotZ_goldilocks_bound {xs ys : List Int} (hlen : xs.length = ys.length)
    (hk : xs.length ≤ maxK)
    (hx : ∀ x ∈ xs, isInt8 x) (hy : ∀ y ∈ ys, isInt8 y) :
    -(2147483648 : Int) ≤ int8DotZ xs ys ∧ int8DotZ xs ys ≤ 2147483648 ∧
      -(halfModulus : Int) ≤ int8DotZ xs ys ∧ int8DotZ xs ys ≤ (halfModulus : Int) := by
  have hb := int8DotZ_bounds hlen hx hy
  have hkZ : (xs.length : Int) ≤ 131072 := by exact_mod_cast hk
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- For `K < 2^17`, the dot product fits strictly inside signed `Int32` (`[-2^31, 2^31 - 1]`). -/
theorem int8DotZ_int32_bound {xs ys : List Int} (hlen : xs.length = ys.length)
    (hk : xs.length < maxK)
    (hx : ∀ x ∈ xs, isInt8 x) (hy : ∀ y ∈ ys, isInt8 y) :
    isInt32 (int8DotZ xs ys) := by
  have hb := int8DotZ_bounds hlen hx hy
  have hkZ : (xs.length : Int) ≤ 131071 := by
    have : xs.length ≤ 131071 := by unfold maxK at hk; omega
    exact_mod_cast this
  constructor <;> linarith

/-! ## Section 2: Formal Aiur `Int8Quire` Circuit (Zero Lookup Tables) -/

/-- Formal Aiur `Int8Quire` module (pure Goldilocks arithmetic, zero lookup tables). -/
def declarations : Modules.Program Nat := aiur_library% Aiur.Library.List.declarations ⟦
module Int8Quire {
  -- Single signed INT8 MAC (`acc + a * b`): 3 columns, degree 2, 0 lookups.
  fn mac(acc: Field, a: Field, b: Field) -> Field {
    acc + a * b
  }

  -- 4-lane INT8 MAC tile (`~2.25` cols/MAC, degree 2, 0 lookups).
  fn dot_tile4(acc: Field, a: [Field; 4], b: [Field; 4]) -> Field {
    acc + a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]
  }

  -- 16-lane INT8 MAC tile matching IxNN `K_TILE = 16` (`~2.06` cols/MAC, degree 2, 0 lookups).
  fn dot_tile16(acc: Field, a: [Field; 16], b: [Field; 16]) -> Field {
    acc
      + a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]
      + a[4] * b[4] + a[5] * b[5] + a[6] * b[6] + a[7] * b[7]
      + a[8] * b[8] + a[9] * b[9] + a[10] * b[10] + a[11] * b[11]
      + a[12] * b[12] + a[13] * b[13] + a[14] * b[14] + a[15] * b[15]
  }

  -- Verification entrypoint for a 16-lane INT8 dot product.
  fn verify_dot_tile16(a: [Field; 16], b: [Field; 16], expected: Field) -> Field {
    let sum = dot_tile16(0, a, b);
    constrain_eq!(sum, expected, "int8 tile16 dot product mismatch");
    1
  }

  -- Zero-lookup signed INT8 range check (`x ∈ [-128, 127]`) via hint `"int8.bits"`.
  -- Pure degree-2 boolean constraints, 0 lookup tables.
  fn check_int8_range(x: Field) -> Field {
    let bits = hint::<[Field; 8]>("int8.bits", x);
    let b0 = bits[0];
    let b1 = bits[1];
    let b2 = bits[2];
    let b3 = bits[3];
    let b4 = bits[4];
    let b5 = bits[5];
    let b6 = bits[6];
    let b7 = bits[7];
    constrain_eq!(b0 * (b0 - 1), 0, "int8 bit0");
    constrain_eq!(b1 * (b1 - 1), 0, "int8 bit1");
    constrain_eq!(b2 * (b2 - 1), 0, "int8 bit2");
    constrain_eq!(b3 * (b3 - 1), 0, "int8 bit3");
    constrain_eq!(b4 * (b4 - 1), 0, "int8 bit4");
    constrain_eq!(b5 * (b5 - 1), 0, "int8 bit5");
    constrain_eq!(b6 * (b6 - 1), 0, "int8 bit6");
    constrain_eq!(b7 * (b7 - 1), 0, "int8 bit7");
    constrain_eq!(
      b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 - 128 * b7,
      x,
      "int8 signed recomposition"
    );
    x
  }

  -- Zero-lookup checked signed INT8 MAC (`a, b ∈ [-128, 127]` enforced in-circuit).
  fn checked_mac(acc: Field, a: Field, b: Field) -> Field {
    let ca = check_int8_range(a);
    let cb = check_int8_range(b);
    acc + ca * cb
  }

  -- Arbitrary-length recursive signed INT8 dot product over `Lists::List<Field>`.
  fn dot_stream(xs: Lists::List<Field>, ys: Lists::List<Field>, acc: Field) -> Field {
    match *xs {
      Lists::Node::Nil => {
        let Lists::Node::Nil = *ys;
        acc
      },
      Lists::Node::Cons(x, xr) => {
        let Lists::Node::Cons(y, yr) = *ys;
        dot_stream(xr, yr, acc + x * y)
      },
    }
  }
}
⟧

/-- Full `Modules.Program F` over Goldilocks for `Int8Quire` (0 tables). -/
def program : Modules.Program F :=
  (Aiur.Library.List.declarations.append declarations).toField F

/-- Pointer-free public entrypoints of `Int8Quire`. -/
def publicEntries : List String := [
  "Int8Quire::mac",
  "Int8Quire::dot_tile4",
  "Int8Quire::dot_tile16",
  "Int8Quire::verify_dot_tile16",
  "Int8Quire::check_int8_range",
  "Int8Quire::checked_mac"
]

/-- Honest host hint provider for `"int8.bits"` (two's-complement bit decomposition of `[-128, 127]`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "int8.bits", .field x =>
      let z := decodeSigned x
      if -128 ≤ z ∧ z ≤ 127 then
        let u : Nat := if z < 0 then (z + 256).toNat else z.toNat
        .ok (.tuple ((List.range 8).map fun i => .field (((u / 2 ^ i) % 2 : Nat) : F)))
      else
        .error (.message s!"int8.bits: value {z} outside [-128, 127]")
    | "int8.bits", _ => .error (.message "int8.bits: expected field key")
    | _, _ => fallback channel key

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Float.Int8Quire.Emitted program publicEntries false
end Emit

/-- Empty static table program for `Int8Quire` (0 tables, 0 maps). -/
def emptyCoreTables : Aiur.Program F := { functions := [], enums := [], tables := [], maps := [] }

theorem emptyCoreTables_checked : Aiur.typecheck emptyCoreTables = .ok () := by
  decide +kernel

/-- Kernel-checked `Generic.Source F` for the emitted `Int8Quire` circuit. -/
def source : Generic.Source F := ⟨Emitted.program, emptyCoreTables, emptyCoreTables_checked⟩

/-- The source semantics world of `Int8Quire`. -/
abbrev W : SourceSemantics.World F := source.world

/-- Deployed preparation matching `source`. -/
def Matches (prepared : Modules.Prepared program) : Prop :=
  prepared.environment.source.program = Emitted.program ∧
    prepared.environment.source.tables = emptyCoreTables

theorem Matches.source_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## Section 4: Direct Formal Aiur `EvalFn` Soundness Proofs -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem find_mac :
    Emitted.program.sourceFunction? "Int8Quire::mac" =
      some { types := [], params := Emitted.Int8Quire.mac.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.mac.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.mac) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile4 :
    Emitted.program.sourceFunction? "Int8Quire::dot_tile4" =
      some { types := [], params := Emitted.Int8Quire.dot_tile4.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.dot_tile4.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.dot_tile4) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile16 :
    Emitted.program.sourceFunction? "Int8Quire::dot_tile16" =
      some { types := [], params := Emitted.Int8Quire.dot_tile16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.dot_tile16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.dot_tile16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_dot_tile16 :
    Emitted.program.sourceFunction? "Int8Quire::verify_dot_tile16" =
      some { types := [], params := Emitted.Int8Quire.verify_dot_tile16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.verify_dot_tile16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.verify_dot_tile16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_int8_range :
    Emitted.program.sourceFunction? "Int8Quire::check_int8_range" =
      some { types := [], params := Emitted.Int8Quire.check_int8_range.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.check_int8_range.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.check_int8_range) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_checked_mac :
    Emitted.program.sourceFunction? "Int8Quire::checked_mac" =
      some { types := [], params := Emitted.Int8Quire.checked_mac.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int8Quire.checked_mac.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int8Quire.checked_mac) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

/-- Exact `EvalFn` soundness of `Int8Quire::mac`. -/
theorem mac_eval_sound {acc a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::mac" [.field acc, .field a, .field b] h r h') :
    r = .field (acc + a * b) ∧ h' = h := by
  have body := EvalFn.function_inv find_mac (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.mac] at body
  set locs : Environment F Nat := [("acc", .field acc), ("a", .field a), ("b", .field b)]
  have hcomp := computes_add (world := W) (h := h) (locals := locs)
    (computes_var (n := "acc") (u := acc) rfl)
    (computes_mul (computes_var (n := "a") (u := a) rfl) (computes_var (n := "b") (u := b) rfl))
  exact hcomp r h' body

/-- Exact `EvalFn` soundness of `Int8Quire::dot_tile4`. -/
theorem dot_tile4_eval_sound {acc : F} {a0 a1 a2 a3 b0 b1 b2 b3 : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::dot_tile4"
      [.field acc, .tuple [.field a0, .field a1, .field a2, .field a3],
       .tuple [.field b0, .field b1, .field b2, .field b3]] h r h') :
    r = .field (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ∧ h' = h := by
  have body := EvalFn.function_inv find_dot_tile4 (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.dot_tile4] at body
  set as : List F := [a0, a1, a2, a3]
  set bs : List F := [b0, b1, b2, b3]
  set locs : Environment F Nat :=
    [("acc", .field acc), ("a", .tuple (as.map Value.field)), ("b", .tuple (bs.map Value.field))]
  have ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)) := rfl
  have hb : locs.find? (·.1 == "b") = some ("b", .tuple (bs.map Value.field)) := rfl
  have hacc : ComputesAt W h locs (.var "acc") acc := computes_var rfl
  have s0 := computes_add hacc (computes_mul (computes_idx_field ha (i := 0) rfl) (computes_idx_field hb (i := 0) rfl))
  have s1 := computes_add s0   (computes_mul (computes_idx_field ha (i := 1) rfl) (computes_idx_field hb (i := 1) rfl))
  have s2 := computes_add s1   (computes_mul (computes_idx_field ha (i := 2) rfl) (computes_idx_field hb (i := 2) rfl))
  have s3 := computes_add s2   (computes_mul (computes_idx_field ha (i := 3) rfl) (computes_idx_field hb (i := 3) rfl))
  exact s3 r h' body

/-- Exact `EvalFn` soundness of `Int8Quire::dot_tile16` (`K_TILE = 16`). -/
theorem dot_tile16_eval_sound {acc : F} {as bs : List F}
    (haLen : as.length = 16) (hbLen : bs.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::dot_tile16"
      [.field acc, .tuple (as.map Value.field), .tuple (bs.map Value.field)] h r h') :
    r = .field ((as.zip bs).foldl (fun s p => s + p.1 * p.2) acc) ∧ h' = h := by
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hbLen
  have body := EvalFn.function_inv find_dot_tile16 (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.dot_tile16] at body
  set asL : List F := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
  set bsL : List F := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
  set locs : Environment F Nat :=
    [("acc", .field acc), ("a", .tuple (asL.map Value.field)), ("b", .tuple (bsL.map Value.field))]
  have ha : locs.find? (·.1 == "a") = some ("a", .tuple (asL.map Value.field)) := rfl
  have hb : locs.find? (·.1 == "b") = some ("b", .tuple (bsL.map Value.field)) := rfl
  have hacc : ComputesAt W h locs (.var "acc") acc := computes_var rfl
  have s0  := computes_add hacc (computes_mul (computes_idx_field ha (i := 0)  rfl) (computes_idx_field hb (i := 0)  rfl))
  have s1  := computes_add s0   (computes_mul (computes_idx_field ha (i := 1)  rfl) (computes_idx_field hb (i := 1)  rfl))
  have s2  := computes_add s1   (computes_mul (computes_idx_field ha (i := 2)  rfl) (computes_idx_field hb (i := 2)  rfl))
  have s3  := computes_add s2   (computes_mul (computes_idx_field ha (i := 3)  rfl) (computes_idx_field hb (i := 3)  rfl))
  have s4  := computes_add s3   (computes_mul (computes_idx_field ha (i := 4)  rfl) (computes_idx_field hb (i := 4)  rfl))
  have s5  := computes_add s4   (computes_mul (computes_idx_field ha (i := 5)  rfl) (computes_idx_field hb (i := 5)  rfl))
  have s6  := computes_add s5   (computes_mul (computes_idx_field ha (i := 6)  rfl) (computes_idx_field hb (i := 6)  rfl))
  have s7  := computes_add s6   (computes_mul (computes_idx_field ha (i := 7)  rfl) (computes_idx_field hb (i := 7)  rfl))
  have s8  := computes_add s7   (computes_mul (computes_idx_field ha (i := 8)  rfl) (computes_idx_field hb (i := 8)  rfl))
  have s9  := computes_add s8   (computes_mul (computes_idx_field ha (i := 9)  rfl) (computes_idx_field hb (i := 9)  rfl))
  have s10 := computes_add s9   (computes_mul (computes_idx_field ha (i := 10) rfl) (computes_idx_field hb (i := 10) rfl))
  have s11 := computes_add s10  (computes_mul (computes_idx_field ha (i := 11) rfl) (computes_idx_field hb (i := 11) rfl))
  have s12 := computes_add s11  (computes_mul (computes_idx_field ha (i := 12) rfl) (computes_idx_field hb (i := 12) rfl))
  have s13 := computes_add s12  (computes_mul (computes_idx_field ha (i := 13) rfl) (computes_idx_field hb (i := 13) rfl))
  have s14 := computes_add s13  (computes_mul (computes_idx_field ha (i := 14) rfl) (computes_idx_field hb (i := 14) rfl))
  have s15 := computes_add s14  (computes_mul (computes_idx_field ha (i := 15) rfl) (computes_idx_field hb (i := 15) rfl))
  exact s15 r h' body

/-- Helper: relate `foldl` of field products to `(accZ + int8DotZ xs ys : F)`. -/
theorem foldl_field_eq_intCast (accZ : Int) (xs ys : List Int) (hlen : xs.length = ys.length) :
    ((xs.map (fun z : Int => (z : F))).zip (ys.map (fun z : Int => (z : F)))).foldl
      (fun s p => s + p.1 * p.2) (accZ : F) = ((accZ + int8DotZ xs ys : Int) : F) := by
  induction xs generalizing ys accZ with
  | nil =>
    cases ys with
    | nil => simp [int8DotZ]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, int8DotZ]
      have hstep : (accZ : F) + (x : F) * (y : F) = ((accZ + x * y : Int) : F) := by push_cast; ring
      rw [hstep, ih (accZ + x * y) ys (by simpa using hlen)]
      congr 1; ring

/-- Helper: invert `let name = bits[idx]; rest`. -/
private theorem step_let_bits_idx {locs : Environment F Nat} {xs : List F} {i : Nat} {v : F}
    {nm : String} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hbits : locs.find? (·.1 == "bits") = some ("bits", .tuple (xs.map Value.field)))
    (hi : xs[i]? = some v)
    (ev : EvalExpr W [] locs (.letValue (.bind nm) (.index (.var "bits") i) rest) h r h') :
    EvalExpr W [] ((nm, .field v) :: locs) rest h r h' := by
  obtain ⟨inp, m, bs, hIdx, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, rfl⟩ := computes_idx_field hbits hi inp m hIdx
  rw [matchPattern_bind] at hM; cases hM
  exact body

/-- Helper: invert `let _ = constrain_eq!(nm * (nm - 1), 0); rest`. -/
private theorem step_let_bit_chk {locs : Environment F Nat} {nm : String} {b : F}
    {msg : Assertion} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hb : locs.find? (·.1 == nm) = some (nm, .field b))
    (ev : EvalExpr W [] locs
      (.letValue .wildcard (.builtin (.assertEq msg)
        [.binary .mul (.var nm) (.binary .sub (.var nm) (.literal 1)), .literal 0]) rest) h r h') :
    (b = 0 ∨ b = 1) ∧ EvalExpr W [] locs rest h r h' := by
  obtain ⟨_, m, bs, hChk, hM, body⟩ := ev.letValue_inv
  obtain ⟨lx, m1, ry, hL, hR, hxy, _⟩ := evalExpr_assertEq_inv hChk
  have hcomp := computes_mul (world := W) (h := h) (computes_var hb)
    (computes_sub (computes_var hb) (computes_lit 1))
  obtain ⟨rfl, rfl⟩ := hcomp lx m1 hL
  obtain ⟨rfl, rfl⟩ := hR.literal_inv
  have hzero : b * (b - 1) = 0 := Value.field.inj hxy
  rw [matchPattern_wildcard] at hM; cases hM
  exact ⟨bool_of_mul_sub_one hzero, body⟩

/-- Exact `EvalFn` soundness of `Int8Quire::check_int8_range`: any accepted field element `x`
is guaranteed to be the cast of an exact signed `INT8` integer `z ∈ [-128, 127]`. -/
theorem check_int8_range_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::check_int8_range" [.field x] h r h') :
    ∃ z : Int, isInt8 z ∧ x = (z : F) ∧ r = .field x ∧ h' = h := by
  have body := EvalFn.function_inv find_check_int8_range (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.check_int8_range] at body
  -- Step 1: let bits = hint::<[Field; 8]>("int8.bits", x)
  obtain ⟨bitsV, m0, bs0, hHint, hMatch0, body⟩ := body.letValue_inv
  rw [Generic.SourceSemantics.evalExpr_hint_iff] at hHint
  obtain ⟨_, cBits, hKey, hTyped, rfl⟩ := hHint
  obtain ⟨_, hm0⟩ := hKey.var_inv
  subst m0
  simp only [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst,
    Generic.Ty.toCore, List.replicate] at hTyped
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hcBits⟩ := constant_typed_field_tuple8 hTyped
  rw [hcBits] at hMatch0
  rw [matchPattern_bind] at hMatch0; cases hMatch0
  simp only [List.cons_append, List.nil_append] at body
  -- Unpack `let b0 = bits[0]` ... `let b7 = bits[7]`
  set bList : List F := [b0, b1, b2, b3, b4, b5, b6, b7]
  change Generic.SourceSemantics.EvalExpr W [] [("bits", .tuple (bList.map Value.field)), ("x", .field x)] _ h r h' at body
  have body := step_let_bits_idx (i := 0) (v := b0) rfl rfl body
  have body := step_let_bits_idx (i := 1) (v := b1) rfl rfl body
  have body := step_let_bits_idx (i := 2) (v := b2) rfl rfl body
  have body := step_let_bits_idx (i := 3) (v := b3) rfl rfl body
  have body := step_let_bits_idx (i := 4) (v := b4) rfl rfl body
  have body := step_let_bits_idx (i := 5) (v := b5) rfl rfl body
  have body := step_let_bits_idx (i := 6) (v := b6) rfl rfl body
  have body := step_let_bits_idx (i := 7) (v := b7) rfl rfl body
  -- Step through the 8 boolean constraints `b_i * (b_i - 1) == 0`
  obtain ⟨hb0, body⟩ := step_let_bit_chk (nm := "b0") rfl body
  obtain ⟨hb1, body⟩ := step_let_bit_chk (nm := "b1") rfl body
  obtain ⟨hb2, body⟩ := step_let_bit_chk (nm := "b2") rfl body
  obtain ⟨hb3, body⟩ := step_let_bit_chk (nm := "b3") rfl body
  obtain ⟨hb4, body⟩ := step_let_bit_chk (nm := "b4") rfl body
  obtain ⟨hb5, body⟩ := step_let_bit_chk (nm := "b5") rfl body
  obtain ⟨hb6, body⟩ := step_let_bit_chk (nm := "b6") rfl body
  obtain ⟨hb7, body⟩ := step_let_bit_chk (nm := "b7") rfl body
  -- Step through signed recomposition constraint
  obtain ⟨_, mR, bsR, hRecomp, hMR, body⟩ := body.letValue_inv
  obtain ⟨lhsV, mL, rhsV, hLhs, hRhs, hEq, _⟩ := evalExpr_assertEq_inv hRecomp
  set bLocs : Environment F Nat :=
    [("b7", .field b7), ("b6", .field b6), ("b5", .field b5), ("b4", .field b4),
     ("b3", .field b3), ("b2", .field b2), ("b1", .field b1), ("b0", .field b0),
     ("bits", .tuple (bList.map Value.field)), ("x", .field x)]
  have hLin :=
    computes_sub (world := W) (h := h) (locals := bLocs)
      (computes_add
        (computes_add
          (computes_add
            (computes_add
              (computes_add
                (computes_add
                  (computes_var (n := "b0") (u := b0) rfl)
                  (computes_mul (computes_lit 2) (computes_var (n := "b1") (u := b1) rfl)))
                (computes_mul (computes_lit 4) (computes_var (n := "b2") (u := b2) rfl)))
              (computes_mul (computes_lit 8) (computes_var (n := "b3") (u := b3) rfl)))
            (computes_mul (computes_lit 16) (computes_var (n := "b4") (u := b4) rfl)))
          (computes_mul (computes_lit 32) (computes_var (n := "b5") (u := b5) rfl)))
        (computes_mul (computes_lit 64) (computes_var (n := "b6") (u := b6) rfl)))
      (computes_mul (computes_lit 128) (computes_var (n := "b7") (u := b7) rfl))
  obtain ⟨rfl, hmL⟩ := hLin lhsV mL hLhs
  subst mL
  obtain ⟨rfl, hmR⟩ := computes_var (world := W) (h := h) (locals := bLocs) (n := "x") (u := x) rfl rhsV mR hRhs
  subst mR
  have hxEq : b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 - 128 * b7 = x :=
    Value.field.inj hEq
  rw [matchPattern_wildcard] at hMR; cases hMR
  simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := computes_var (world := W) (h := h) (locals := bLocs) (n := "x") (u := x) rfl r h' body
  have mkBit : ∀ {b : F}, b = 0 ∨ b = 1 → ∃ d : Int, (d = 0 ∨ d = 1) ∧ b = (d : F) := by
    rintro b (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inr rfl, by simp⟩
  obtain ⟨d0, hd0, rfl⟩ := mkBit hb0
  obtain ⟨d1, hd1, rfl⟩ := mkBit hb1
  obtain ⟨d2, hd2, rfl⟩ := mkBit hb2
  obtain ⟨d3, hd3, rfl⟩ := mkBit hb3
  obtain ⟨d4, hd4, rfl⟩ := mkBit hb4
  obtain ⟨d5, hd5, rfl⟩ := mkBit hb5
  obtain ⟨d6, hd6, rfl⟩ := mkBit hb6
  obtain ⟨d7, hd7, rfl⟩ := mkBit hb7
  refine ⟨d0 + 2 * d1 + 4 * d2 + 8 * d3 + 16 * d4 + 32 * d5 + 64 * d6 - 128 * d7, ?_, ?_, rfl, rfl⟩
  · constructor <;> rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;>
      rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl <;>
      rcases hd4 with rfl | rfl <;> rcases hd5 with rfl | rfl <;>
      rcases hd6 with rfl | rfl <;> rcases hd7 with rfl | rfl <;> omega
  · rw [← hxEq]; push_cast; rfl

/-- Exact `EvalFn` soundness of `Int8Quire::checked_mac`: BOTH inputs are guaranteed to be
signed `INT8` values in `[-128, 127]`, and the output equals `acc + a * b`. -/
theorem checked_mac_eval_sound {acc a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::checked_mac" [.field acc, .field a, .field b] h r h') :
    ∃ za zb : Int, isInt8 za ∧ isInt8 zb ∧ a = (za : F) ∧ b = (zb : F) ∧
      r = .field (acc + (za * zb : Int)) ∧ h' = h := by
  have body := EvalFn.function_inv find_checked_mac (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.checked_mac] at body
  obtain ⟨caV, m1, bs1, hCall1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hArgs1, hFn1⟩ := hCall1.call_inv
  obtain ⟨v1, vs1', m1'', rfl, hVar1, hNil1⟩ := hArgs1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hNil1.nil_inv
  subst m1'
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "a") (u := a) rfl v1 m1'' hVar1
  subst m1''
  simp only [instanceName_plain_some] at hFn1
  obtain ⟨za, hza, rfl, rfl, hm1⟩ := check_int8_range_eval_sound hFn1
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨cbV, m2, bs2, hCall2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hArgs2, hFn2⟩ := hCall2.call_inv
  obtain ⟨v2, vs2', m2'', rfl, hVar2, hNil2⟩ := hArgs2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hNil2.nil_inv
  subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "b") (u := b) rfl v2 m2'' hVar2
  subst m2''
  simp only [instanceName_plain_some] at hFn2
  obtain ⟨zb, hzb, rfl, rfl, hm2⟩ := check_int8_range_eval_sound hFn2
  subst m2
  rw [matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  set cLocs : Environment F Nat :=
    [("cb", .field (zb : F)), ("ca", .field (za : F)),
     ("acc", .field acc), ("a", .field (za : F)), ("b", .field (zb : F))]
  have hcomp := computes_add (world := W) (h := h) (locals := cLocs)
    (computes_var (n := "acc") (u := acc) rfl)
    (computes_mul (computes_var (n := "ca") (u := (za : F)) rfl)
      (computes_var (n := "cb") (u := (zb : F)) rfl))
  obtain ⟨rfl, rfl⟩ := hcomp r h' body
  refine ⟨za, zb, hza, hzb, rfl, rfl, ?_, rfl⟩
  congr 1; push_cast; rfl

/-- Exact `EvalFn` soundness of `Int8Quire::verify_dot_tile16`. -/
theorem verify_dot_tile16_eval_sound {as bs : List F} {expected : F}
    (haLen : as.length = 16) (hbLen : bs.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int8Quire::verify_dot_tile16"
      [.tuple (as.map Value.field), .tuple (bs.map Value.field), .field expected] h r h') :
    expected = (as.zip bs).foldl (fun s p => s + p.1 * p.2) 0 ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_dot_tile16 (by decide +kernel) ev
  dsimp only [Emitted.Int8Quire.verify_dot_tile16] at body
  obtain ⟨sumV, m1, bs1, hCall, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs, m1', hArgs, hFn⟩ := hCall.call_inv
  obtain ⟨v0, vs1, m0', rfl, hArg0, hArgs1⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := hArg0.literal_inv
  subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hArg1, hArgs2⟩ := hArgs1.cons_inv
  obtain ⟨hl1, hm1''⟩ := hArg1.var_inv
  subst m1''
  change some ("a", .tuple (as.map Value.field)) = some ("a", v1) at hl1; cases hl1
  obtain ⟨v2, vs3, m2'', rfl, hArg2, hNil⟩ := hArgs2.cons_inv
  obtain ⟨hl2, hm2''⟩ := hArg2.var_inv
  subst m2''
  change some ("b", .tuple (bs.map Value.field)) = some ("b", v2) at hl2; cases hl2
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv
  subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨rfl, hm1⟩ := dot_tile16_eval_sound haLen hbLen hFn
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m2, bs2, hEq, hM2, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "sum") rfl lx mL hLx
  subst mL
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "expected") (u := expected) rfl ry m2 hRy
  subst m2
  have hsum : (as.zip bs).foldl (fun s p => s + p.1 * p.2) 0 = expected := Value.field.inj hxy
  rw [matchPattern_wildcard] at hM2; cases hM2
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  exact ⟨hsum.symm, rfl, rfl⟩

/-! ## Section 5: Headline AIR Soundness Theorems (`int8DotAir_sound`) -/

/-- Single `checked_mac` AIR soundness: any accepting Formal Aiur AIR trace enforces
`a, b ∈ [-128, 127]` with zero lookup tables and outputs `acc + a * b`. -/
theorem int8CheckedMacAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {acc a b outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Int8Quire::checked_mac", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [.field acc, .field a, .field b]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ za zb : Int, isInt8 za ∧ isInt8 zb ∧ a = (za : F) ∧ b = (zb : F) ∧
      outF = acc + (za * zb : Int) := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨za, zb, hza, hzb, ha, hb, hres, _⟩ := checked_mac_eval_sound hev
  cases hres
  exact ⟨za, zb, hza, hzb, ha, hb, rfl⟩

/-- Chained multi-tile AIR trace predicate: a sequence of `T` accepting `Int8Quire::dot_tile16`
AIR traces chaining `acc_0 = 0 → acc_1 → … → acc_T = outF` over tiles `(aTiles, bTiles)`. -/
def ChainedDotTile16Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List Int) → List (List Int) → F → Prop
  | accIn, [], [], accOut => accIn = accOut
  | accIn, aT :: aRest, bT :: bRest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      aT.length = 16 ∧ bT.length = 16 ∧
      compiled.artifact.check rom ⟨"Int8Quire::dot_tile16", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn,
          .tuple ((aT.map fun z : Int => (z : F)).map Value.field),
          .tuple ((bT.map fun z : Int => (z : F)).map Value.field)]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedDotTile16Trace compiled accMid aRest bRest accOut
  | _, _, _, _ => False

private theorem chainedDotTile16_field_eq {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (accZ : Int) (aTiles bTiles : List (List Int)) (outF : F)
    (htrace : ChainedDotTile16Trace compiled (accZ : F) aTiles bTiles outF) :
    aTiles.flatten.length = bTiles.flatten.length ∧
      outF = ((accZ + int8DotZ aTiles.flatten bTiles.flatten : Int) : F) := by
  induction aTiles generalizing bTiles accZ with
  | nil =>
    cases bTiles with
    | nil =>
      simp only [ChainedDotTile16Trace] at htrace
      simp [int8DotZ, htrace]
    | cons _ _ => exact False.elim htrace
  | cons aT aRest ih =>
    cases bTiles with
    | nil => exact False.elim htrace
    | cons bT bRest =>
      obtain ⟨accMid, rom, wires, output, rows, ha16, hb16, hchk, hargs, hdec, hrest⟩ := htrace
      obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
      obtain ⟨hMid, _⟩ := dot_tile16_eval_sound (by simp [ha16]) (by simp [hb16]) hev
      cases hMid
      have hstep := foldl_field_eq_intCast accZ aT bT (by omega)
      rw [hstep] at hrest
      obtain ⟨hlenRest, houtRest⟩ := ih (accZ + int8DotZ aT bT) bRest hrest
      refine ⟨?_, ?_⟩
      · simp [List.flatten_cons, ha16, hb16, hlenRest]
      · rw [List.flatten_cons, List.flatten_cons, int8DotZ_append (by omega)]
        rw [houtRest]
        congr 1; ring

/-- **Headline Theorem (`int8DotAir_sound`)**: Any accepting chained Formal Aiur `Int8Quire`
AIR trace over `K ≤ 2^17` signed `INT8` inputs (`xs = aTiles.flatten`, `ys = bTiles.flatten`)
implies:
1. Exact signed `ℤ` dot product with **zero Goldilocks modular wraparound**:
   `decodeSigned outF = int8DotZ xs ys`.
2. Exact agreement with `K_TILE`-independent associative `ℤ` reduction for ANY `tileSize > 0`:
   `decodeSigned outF = int8DotZTiled tileSize ht xs ys`.
3. Exact `Int32` range guarantee (`isInt32 (decodeSigned outF)`) whenever `xs.length < 2^17`. -/
theorem int8DotAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {aTiles bTiles : List (List Int)} {outF : F}
    (htrace : ChainedDotTile16Trace compiled 0 aTiles bTiles outF)
    (hk : aTiles.flatten.length ≤ maxK)
    (hx : ∀ x ∈ aTiles.flatten, isInt8 x)
    (hy : ∀ y ∈ bTiles.flatten, isInt8 y) :
    let xs := aTiles.flatten
    let ys := bTiles.flatten
    xs.length = ys.length ∧
      decodeSigned outF = int8DotZ xs ys ∧
      (∀ (tileSize : Nat) (ht : 0 < tileSize),
        decodeSigned outF = int8DotZTiled tileSize ht xs ys) ∧
      (xs.length < maxK → isInt32 (decodeSigned outF)) := by
  obtain ⟨hlen, hout⟩ := chainedDotTile16_field_eq compiled 0 aTiles bTiles outF
    (by simpa using htrace)
  simp only [Int.zero_add] at hout
  have hbounds := int8DotZ_goldilocks_bound hlen hk hx hy
  have hdec : decodeSigned outF = int8DotZ aTiles.flatten bTiles.flatten := by
    rw [hout]
    exact decodeSigned_intCast hbounds.2.2.1 hbounds.2.2.2
  refine ⟨hlen, hdec, ?_, ?_⟩
  · intro tileSize ht
    rw [hdec, int8DotZ_tiled_eq tileSize ht _ _ hlen]
  · intro hlt
    rw [hdec]
    exact int8DotZ_int32_bound hlen hlt hx hy

/-- Single-tile `ModulesArtifact` AIR soundness for `Int8Quire::verify_dot_tile16`. -/
theorem int8VerifyTile16ModulesAir_sound {prepared : Modules.Prepared program}
    (m : Matches prepared) (compiled : Optimized.ModulesArtifact prepared)
    {rom : WireROM F} {xs ys : List Int} {expected outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (hx16 : xs.length = 16) (hy16 : ys.length = 16)
    (hx : ∀ x ∈ xs, isInt8 x) (hy : ∀ y ∈ ys, isInt8 y)
    (hres : ∀ entry, prepared.find? "Int8Quire::verify_dot_tile16" = some entry →
      entry.resolved.name = "Int8Quire::verify_dot_tile16")
    (checked : compiled.check rom "Int8Quire::verify_dot_tile16" wires output rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues [.tuple ((xs.map fun z : Int => (z : F)).map Value.field),
        .tuple ((ys.map fun z : Int => (z : F)).map Value.field), .field expected]))
    (decoded : output.decode compiled.specialized.program.enums = some (.field outF)) :
    decodeSigned expected = int8DotZ xs ys ∧ isInt32 (decodeSigned expected) ∧ outF = 1 := by
  obtain ⟨entry, _, hfind, hev⟩ :=
    modulesArtifact_check_sound_field compiled checked arguments decoded
  rw [m.world_eq, hres entry hfind] at hev
  obtain ⟨hexp, hout1, _⟩ := verify_dot_tile16_eval_sound (by simp [hx16]) (by simp [hy16]) hev
  cases hout1
  have hfold := foldl_field_eq_intCast 0 xs ys (by omega)
  simp only [Int.zero_add, Int.cast_zero] at hfold
  rw [hfold] at hexp
  have hb := int8DotZ_goldilocks_bound (by omega) (by unfold maxK; omega) hx hy
  have hdec : decodeSigned expected = int8DotZ xs ys := by
    rw [hexp]; exact decodeSigned_intCast hb.2.2.1 hb.2.2.2
  exact ⟨hdec, hdec ▸ int8DotZ_int32_bound (by omega) (by unfold maxK; omega) hx hy, rfl⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Float.Int8Quire.int8DotAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int8DotAir_sound

/-- info: 'IxCCAiurZkml.Float.Int8Quire.int8CheckedMacAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int8CheckedMacAir_sound

/-- info: 'IxCCAiurZkml.Float.Int8Quire.int8VerifyTile16ModulesAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int8VerifyTile16ModulesAir_sound

end IxCCAiurZkml.Float.Int8Quire
