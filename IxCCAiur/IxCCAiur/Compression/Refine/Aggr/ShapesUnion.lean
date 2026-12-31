import IxCCAiur.Compression.Refine.Aggr.ShapesOrder
import IxCCAiur.Compression.Refine.Aggr.ShapesSets

/-! # Unions and disjointness of sorted 64-byte `B2M16` address lists (`Refine.Aggregation`)

Pure 64-byte `B2M16` mirrors and circuit refinements for the sorted set operations on
`Lists::List<B2M16::Address64Ref>`:

* `addr64Key`, `aggrAddressOrder64_spec`: exact correspondence between `aggrAddressOrder64`
  and the 512-bit big-endian total order on `Addr64`;
* `StrictSorted64`: strict ascending order under `addr64Key`;
* `assert_union_refines` / `assert_union_refines'`: `Aggregation::aggr_assert_union` refines
  `aggrAssertUnion64Fuel` / `aggrAssertUnion64` (`aggrAssertUnion64_sound`);
* `assert_disjoint_union_refines` / `assert_disjoint_union_refines'`:
  `Aggregation::aggr_assert_disjoint_union` refines `aggrAssertDisjointUnion64Fuel` /
  `aggrAssertDisjointUnion64` (`aggrAssertDisjointUnion64_sound`);
* `assert_disjoint_refines` / `assert_disjoint_refines'`: `Aggregation::aggr_assert_disjoint`
  refines `aggrAssertDisjoint64Fuel` / `aggrAssertDisjoint64` (`aggrAssertDisjoint64_sound`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open Refine.Aggr.B2M16 (Addr64 RepAddr64 address64_eq_refines)

/-! ## Small field values and total order on 64-byte `B2M16` addresses -/

/-- A small natural (`≤ 2`) is determined by its field element. -/
theorem small_of_natV {n k : Nat} (hn : n ≤ 2) (hk : k ≤ 2) (e : natV n = .field (k : F)) :
    n = k :=
  natCast_inj (lt_of_le_of_lt hn (by decide)) (lt_of_le_of_lt hk (by decide)) (Value.field.inj e)

theorem order64_eq_zero {a b : Addr64} (h : natV (aggrAddressOrder64 a b) = .field 0) :
    aggrAddressOrder64 a b = 0 :=
  small_of_natV (aggrAddressOrder64_le a b) (k := 0) (by omega) (by simpa using h)

theorem order64_eq_one {a b : Addr64} (h : natV (aggrAddressOrder64 a b) = .field 1) :
    aggrAddressOrder64 a b = 1 :=
  small_of_natV (aggrAddressOrder64_le a b) (k := 1) (by omega) (by simpa using h)

theorem order64_ne {a b : Addr64} {k : Nat} (h : natV (aggrAddressOrder64 a b) ≠ .field (k : F)) :
    aggrAddressOrder64 a b ≠ k := by
  intro hk; apply h; rw [hk]

theorem order64_eq_two {a b : Addr64} (n0 : aggrAddressOrder64 a b ≠ 0)
    (n1 : aggrAddressOrder64 a b ≠ 1) : aggrAddressOrder64 a b = 2 := by
  have := aggrAddressOrder64_le a b; omega

/-- Big-endian 256-bit numeric key of eight 32-bit words. -/
def words8Key (w : Fin 8 → UInt32) : Nat :=
  (w 0).toNat * 2 ^ 224 +
  ((w 1).toNat * 2 ^ 192 +
  ((w 2).toNat * 2 ^ 160 +
  ((w 3).toNat * 2 ^ 128 +
  ((w 4).toNat * 2 ^ 96 +
  ((w 5).toNat * 2 ^ 64 +
  ((w 6).toNat * 2 ^ 32 + (w 7).toNat))))))

/-- Big-endian 512-bit numeric key of a 64-byte `B2M16` address. -/
def addr64Key (a : Addr64) : Nat :=
  words8Key (addr64HalfWords a 0 (by decide)) * 2 ^ 256 +
    words8Key (addr64HalfWords a 32 (by decide))

private theorem ordStep_comb {M x y rx ry k : Nat} (hrx : rx < M) (hry : ry < M)
    (hk : (k = 0 ↔ rx < ry) ∧ (k = 1 ↔ rx = ry) ∧ (k = 2 ↔ ry < rx)) :
    (ordStep x y k = 0 ↔ x * M + rx < y * M + ry) ∧
    (ordStep x y k = 1 ↔ x * M + rx = y * M + ry) ∧
    (ordStep x y k = 2 ↔ y * M + ry < x * M + rx) := by
  unfold ordStep
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, hk.1, hk.2.1, hk.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · by_cases hlt : x < y
    · have hle : (x + 1) * M ≤ y * M := Nat.mul_le_mul_right M hlt
      have hstr : x * M + rx < y * M + ry := by
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      simp only [hxy, hlt, ↓reduceIte]
      refine ⟨by simp [hstr], by simp; omega, by simp; omega⟩
    · have hgt : y < x := by omega
      have hle : (y + 1) * M ≤ x * M := Nat.mul_le_mul_right M hgt
      have hstr : y * M + ry < x * M + rx := by
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      simp only [hxy, hlt, ↓reduceIte]
      refine ⟨by simp; omega, by simp; omega, by simp [hstr]⟩

private theorem pair_lt_mul {B M x r : Nat} (hx : x < B) (hr : r < M) : x * M + r < B * M := by
  have h1 : (x + 1) * M ≤ B * M := Nat.mul_le_mul_right M hx
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pair_eq_iff {M x y rx ry : Nat} (hrx : rx < M) (hry : ry < M) :
    x * M + rx = y * M + ry ↔ x = y ∧ rx = ry := by
  constructor
  · intro heq
    by_cases hxy : x = y
    · exact ⟨hxy, by subst hxy; omega⟩
    · by_cases hlt : x < y
      · have h1 : (x + 1) * M ≤ y * M := Nat.mul_le_mul_right M hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · have h1 : (y + 1) * M ≤ x * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rintro ⟨rfl, rfl⟩; rfl

private theorem u32_step_lt {n : Nat} {x r : Nat} (hx : x < 2 ^ 32) (hr : r < 2 ^ n) :
    x * 2 ^ n + r < 2 ^ (32 + n) := by
  rw [Nat.pow_add]
  exact pair_lt_mul hx hr

private theorem words8Key_lt (w : Fin 8 → UInt32) : words8Key w < 2 ^ 256 := by
  unfold words8Key
  exact u32_step_lt (w 0).toNat_lt (u32_step_lt (w 1).toNat_lt (u32_step_lt (w 2).toNat_lt
    (u32_step_lt (w 3).toNat_lt (u32_step_lt (w 4).toNat_lt (u32_step_lt (w 5).toNat_lt
      (u32_step_lt (w 6).toNat_lt (w 7).toNat_lt))))))

private theorem ordStep_last_spec (x y : Nat) :
    (ordStep x y 1 = 0 ↔ x < y) ∧
    (ordStep x y 1 = 1 ↔ x = y) ∧
    (ordStep x y 1 = 2 ↔ y < x) := by
  unfold ordStep
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hlt : x < y
    · simp only [hxy, hlt, ↓reduceIte]; exact ⟨by simp, by simp, by simp; omega⟩
    · simp only [hxy, hlt, ↓reduceIte]; exact ⟨by simp, by simp, by simp; omega⟩

private theorem order8w_spec (a b : Fin 8 → UInt32) :
    (order8w a b = 0 ↔ words8Key a < words8Key b) ∧
    (order8w a b = 1 ↔ words8Key a = words8Key b) ∧
    (order8w a b = 2 ↔ words8Key b < words8Key a) := by
  have lt7a := (a 7).toNat_lt; have lt7b := (b 7).toNat_lt
  have lt6a := u32_step_lt (a 6).toNat_lt lt7a; have lt6b := u32_step_lt (b 6).toNat_lt lt7b
  have lt5a := u32_step_lt (a 5).toNat_lt lt6a; have lt5b := u32_step_lt (b 5).toNat_lt lt6b
  have lt4a := u32_step_lt (a 4).toNat_lt lt5a; have lt4b := u32_step_lt (b 4).toNat_lt lt5b
  have lt3a := u32_step_lt (a 3).toNat_lt lt4a; have lt3b := u32_step_lt (b 3).toNat_lt lt4b
  have lt2a := u32_step_lt (a 2).toNat_lt lt3a; have lt2b := u32_step_lt (b 2).toNat_lt lt3b
  have lt1a := u32_step_lt (a 1).toNat_lt lt2a; have lt1b := u32_step_lt (b 1).toNat_lt lt2b
  exact ordStep_comb lt1a lt1b (ordStep_comb lt2a lt2b (ordStep_comb lt3a lt3b
    (ordStep_comb lt4a lt4b (ordStep_comb lt5a lt5b (ordStep_comb lt6a lt6b
      (ordStep_comb lt7a lt7b (ordStep_last_spec (a 7).toNat (b 7).toNat)))))))

private theorem words8Key_inj {a b : Fin 8 → UInt32} (h : words8Key a = words8Key b) : a = b := by
  have lt7a := (a 7).toNat_lt; have lt7b := (b 7).toNat_lt
  have lt6a := u32_step_lt (a 6).toNat_lt lt7a; have lt6b := u32_step_lt (b 6).toNat_lt lt7b
  have lt5a := u32_step_lt (a 5).toNat_lt lt6a; have lt5b := u32_step_lt (b 5).toNat_lt lt6b
  have lt4a := u32_step_lt (a 4).toNat_lt lt5a; have lt4b := u32_step_lt (b 4).toNat_lt lt5b
  have lt3a := u32_step_lt (a 3).toNat_lt lt4a; have lt3b := u32_step_lt (b 3).toNat_lt lt4b
  have lt2a := u32_step_lt (a 2).toNat_lt lt3a; have lt2b := u32_step_lt (b 2).toNat_lt lt3b
  have lt1a := u32_step_lt (a 1).toNat_lt lt2a; have lt1b := u32_step_lt (b 1).toNat_lt lt2b
  unfold words8Key at h
  obtain ⟨e0, h⟩ := (pair_eq_iff lt1a lt1b).mp h
  obtain ⟨e1, h⟩ := (pair_eq_iff lt2a lt2b).mp h
  obtain ⟨e2, h⟩ := (pair_eq_iff lt3a lt3b).mp h
  obtain ⟨e3, h⟩ := (pair_eq_iff lt4a lt4b).mp h
  obtain ⟨e4, h⟩ := (pair_eq_iff lt5a lt5b).mp h
  obtain ⟨e5, h⟩ := (pair_eq_iff lt6a lt6b).mp h
  obtain ⟨e6, e7⟩ := (pair_eq_iff lt7a lt7b).mp h
  funext i
  fin_cases i <;> exact UInt32.toNat_inj.mp (by assumption)

private theorem packBe4U32_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : packBe4U32 a0 a1 a2 a3 = packBe4U32 b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hn := congrArg UInt32.toNat h
  rw [packBe4U32_toNat, packBe4U32_toNat] at hn
  unfold packBe4 at hn
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
    UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩

/-- `addr64Key` is injective on 64-byte `B2M16` addresses. -/
theorem addr64Key_inj {a b : Addr64} (h : addr64Key a = addr64Key b) : a = b := by
  unfold addr64Key at h
  obtain ⟨hlo, hhi⟩ := (pair_eq_iff (words8Key_lt _) (words8Key_lt _)).mp h
  have hloW := words8Key_inj hlo
  have hhiW := words8Key_inj hhi
  apply Vector.ext
  intro i hi
  by_cases h32 : i < 32
  · have hw := congrFun hloW ⟨i / 4, by omega⟩
    simp only [addr64HalfWords, Nat.zero_add] at hw
    obtain ⟨e0, e1, e2, e3⟩ := packBe4U32_inj hw
    have hrem : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨
        i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 := by omega
    have hcongr (j : Nat) (hj : j < 64) (he : i = j) (hv : a[j] = b[j]) : a[i] = b[i] := by
      subst he; exact hv
    rcases hrem with he | he | he | he
    · exact hcongr (4 * (i / 4)) (by omega) he e0
    · exact hcongr (4 * (i / 4) + 1) (by omega) he e1
    · exact hcongr (4 * (i / 4) + 2) (by omega) he e2
    · exact hcongr (4 * (i / 4) + 3) (by omega) he e3
  · have hw := congrFun hhiW ⟨(i - 32) / 4, by omega⟩
    simp only [addr64HalfWords] at hw
    obtain ⟨e0, e1, e2, e3⟩ := packBe4U32_inj hw
    have hrem : i = 32 + 4 * ((i - 32) / 4) ∨ i = 32 + 4 * ((i - 32) / 4) + 1 ∨
        i = 32 + 4 * ((i - 32) / 4) + 2 ∨ i = 32 + 4 * ((i - 32) / 4) + 3 := by omega
    have hcongr (j : Nat) (hj : j < 64) (he : i = j) (hv : a[j] = b[j]) : a[i] = b[i] := by
      subst he; exact hv
    rcases hrem with he | he | he | he
    · exact hcongr (32 + 4 * ((i - 32) / 4)) (by omega) he e0
    · exact hcongr (32 + 4 * ((i - 32) / 4) + 1) (by omega) he e1
    · exact hcongr (32 + 4 * ((i - 32) / 4) + 2) (by omega) he e2
    · exact hcongr (32 + 4 * ((i - 32) / 4) + 3) (by omega) he e3

/-- Exact characterization of `aggrAddressOrder64` against the 512-bit big-endian key `addr64Key`. -/
theorem aggrAddressOrder64_spec (a b : Addr64) :
    (aggrAddressOrder64 a b = 0 ↔ addr64Key a < addr64Key b) ∧
    (aggrAddressOrder64 a b = 1 ↔ a = b) ∧
    (aggrAddressOrder64 a b = 2 ↔ addr64Key b < addr64Key a) := by
  have hlo := order8w_spec (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide))
  have hhi := order8w_spec (addr64HalfWords a 32 (by decide)) (addr64HalfWords b 32 (by decide))
  have hcomb := ordStep_comb (x := words8Key (addr64HalfWords a 0 (by decide)))
    (y := words8Key (addr64HalfWords b 0 (by decide)))
    (words8Key_lt _) (words8Key_lt _) hhi
  have hord : aggrAddressOrder64 a b =
      ordStep (words8Key (addr64HalfWords a 0 (by decide)))
        (words8Key (addr64HalfWords b 0 (by decide)))
        (order8w (addr64HalfWords a 32 (by decide)) (addr64HalfWords b 32 (by decide))) := by
    unfold aggrAddressOrder64 ordStep
    dsimp only
    by_cases h1 : order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)) = 1
    · have heq := hlo.2.1.mp h1
      simp [h1, heq]
    · have hne : words8Key (addr64HalfWords a 0 (by decide)) ≠
          words8Key (addr64HalfWords b 0 (by decide)) := fun e => h1 (hlo.2.1.mpr e)
      by_cases h0 : order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)) = 0
      · have hlt := hlo.1.mp h0
        simp [hne, h0, hlt]
      · have h2 : order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)) = 2 := by
          have := order8w_le (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)); omega
        have hgt := hlo.2.2.mp h2
        have hnlt : ¬ words8Key (addr64HalfWords a 0 (by decide)) <
            words8Key (addr64HalfWords b 0 (by decide)) := by omega
        simp [hne, h2, hnlt]
  rw [hord]
  refine ⟨hcomb.1, ?_, hcomb.2.2⟩
  rw [hcomb.2.1]
  exact ⟨addr64Key_inj, fun e => congrArg addr64Key e⟩

/-! ## Strict sortedness and 64-byte pure set mirrors -/

/-- Strict ascending big-endian order on a list of 64-byte `B2M16` addresses. -/
def StrictSorted64 : List Addr64 → Prop
  | [] => True
  | a :: rest => (∀ b ∈ rest, addr64Key a < addr64Key b) ∧ StrictSorted64 rest

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_union`. -/
def aggrAssertUnion64Fuel : Nat → List Addr64 → List Addr64 → List Addr64 → Nat
  | 0, _, _, _ => 0
  | _ + 1, [], right, output => if right = output then 1 else 0
  | _ + 1, a :: ar, [], output => if a :: ar = output then 1 else 0
  | fuel + 1, a :: ar, b :: br, output =>
    match output with
    | [] => 0
    | o :: or_ =>
      let ord := aggrAddressOrder64 a b
      if ord = 0 then
        if a = o then aggrAssertUnion64Fuel fuel ar (b :: br) or_ else 0
      else if ord = 1 then
        if a = o then aggrAssertUnion64Fuel fuel ar br or_ else 0
      else
        if b = o then aggrAssertUnion64Fuel fuel (a :: ar) br or_ else 0

/-- Pure 64-byte `aggrAssertUnion64` with sufficient structural fuel. -/
def aggrAssertUnion64 (left right output : List Addr64) : Nat :=
  aggrAssertUnion64Fuel (left.length + right.length + 1) left right output

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_disjoint_union`. -/
def aggrAssertDisjointUnion64Fuel : Nat → List Addr64 → List Addr64 → List Addr64 → Nat
  | 0, _, _, _ => 0
  | _ + 1, [], right, output => if right = output then 1 else 0
  | _ + 1, a :: ar, [], output => if a :: ar = output then 1 else 0
  | fuel + 1, a :: ar, b :: br, output =>
    match output with
    | [] => 0
    | o :: or_ =>
      let ord := aggrAddressOrder64 a b
      if ord = 0 then
        if a = o then aggrAssertDisjointUnion64Fuel fuel ar (b :: br) or_ else 0
      else if ord = 1 then 0
      else
        if b = o then aggrAssertDisjointUnion64Fuel fuel (a :: ar) br or_ else 0

/-- Pure 64-byte `aggrAssertDisjointUnion64` with sufficient structural fuel. -/
def aggrAssertDisjointUnion64 (left right output : List Addr64) : Nat :=
  aggrAssertDisjointUnion64Fuel (left.length + right.length + 1) left right output

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_disjoint`. -/
def aggrAssertDisjoint64Fuel : Nat → List Addr64 → List Addr64 → Nat
  | 0, _, _ => 0
  | _ + 1, [], _ => 1
  | _ + 1, _ :: _, [] => 1
  | fuel + 1, a :: ar, b :: br =>
    let ord := aggrAddressOrder64 a b
    if ord = 0 then aggrAssertDisjoint64Fuel fuel ar (b :: br)
    else if ord = 1 then 0
    else aggrAssertDisjoint64Fuel fuel (a :: ar) br

/-- Pure 64-byte `aggrAssertDisjoint64` with sufficient structural fuel. -/
def aggrAssertDisjoint64 (left right : List Addr64) : Nat :=
  aggrAssertDisjoint64Fuel (left.length + right.length + 1) left right

/-! ## Soundness of the pure 64-byte set mirrors -/

private theorem mem_cons_union_left {a d : Addr64} {D M O : List Addr64}
    (ih : a ∈ O ↔ a ∈ D ∨ a ∈ M) : a ∈ d :: O ↔ a ∈ d :: D ∨ a ∈ M := by
  simp only [List.mem_cons, ih]
  constructor
  · rintro (rfl | hD | hM)
    · exact .inl (.inl rfl)
    · exact .inl (.inr hD)
    · exact .inr hM
  · rintro ((rfl | hD) | hM)
    · exact .inl rfl
    · exact .inr (.inl hD)
    · exact .inr (.inr hM)

private theorem mem_cons_union_both {a d : Addr64} {D G O : List Addr64}
    (ih : a ∈ O ↔ a ∈ D ∨ a ∈ G) : a ∈ d :: O ↔ a ∈ d :: D ∨ a ∈ d :: G := by
  simp only [List.mem_cons, ih]
  constructor
  · rintro (rfl | hD | hG)
    · exact .inl (.inl rfl)
    · exact .inl (.inr hD)
    · exact .inr (.inr hG)
  · rintro ((rfl | hD) | (rfl | hG))
    · exact .inl rfl
    · exact .inr (.inl hD)
    · exact .inl rfl
    · exact .inr (.inr hG)

private theorem mem_cons_union_right {a g : Addr64} {L G O : List Addr64}
    (ih : a ∈ O ↔ a ∈ L ∨ a ∈ G) : a ∈ g :: O ↔ a ∈ L ∨ a ∈ g :: G := by
  simp only [List.mem_cons, ih]
  constructor
  · rintro (rfl | hL | hG)
    · exact .inr (.inl rfl)
    · exact .inl hL
    · exact .inr (.inr hG)
  · rintro (hL | rfl | hG)
    · exact .inr (.inl hL)
    · exact .inl rfl
    · exact .inr (.inr hG)

theorem aggrAssertUnion64Fuel_sound : ∀ (fuel : Nat) (L M O : List Addr64),
    aggrAssertUnion64Fuel fuel L M O = 1 → ∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M
  | 0, _, _, _, h => by simp [aggrAssertUnion64Fuel] at h
  | _ + 1, [], M, O, h => by
    simp only [aggrAssertUnion64Fuel] at h
    split_ifs at h with heq
    subst heq; intro a; simp
  | _ + 1, d :: D, [], O, h => by
    simp only [aggrAssertUnion64Fuel] at h
    split_ifs at h with heq
    subst heq; intro a; simp
  | _ + 1, _ :: _, _ :: _, [], h => by
    simp [aggrAssertUnion64Fuel] at h
  | fuel + 1, d :: D, g :: G, o :: O, h => by
    simp only [aggrAssertUnion64Fuel] at h
    by_cases h0 : aggrAddressOrder64 d g = 0
    · simp only [h0, ↓reduceIte] at h
      split_ifs at h with hdo
      subst hdo
      exact fun a => mem_cons_union_left (aggrAssertUnion64Fuel_sound fuel D (g :: G) O h a)
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : aggrAddressOrder64 d g = 1
      · simp only [h1, ↓reduceIte] at h
        have hdg : d = g := (aggrAddressOrder64_spec d g).2.1.mp h1
        subst hdg
        split_ifs at h with hdo
        subst hdo
        exact fun a => mem_cons_union_both (aggrAssertUnion64Fuel_sound fuel D G O h a)
      · simp only [h1, ↓reduceIte] at h
        split_ifs at h with hgo
        subst hgo
        exact fun a => mem_cons_union_right (aggrAssertUnion64Fuel_sound fuel (d :: D) G O h a)

theorem aggrAssertUnion64_sound {L M O : List Addr64} (h : aggrAssertUnion64 L M O = 1) :
    ∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M :=
  aggrAssertUnion64Fuel_sound _ L M O h

theorem aggrAssertDisjoint64Fuel_sound : ∀ (fuel : Nat) (L M : List Addr64),
    StrictSorted64 L → StrictSorted64 M →
    aggrAssertDisjoint64Fuel fuel L M = 1 → ∀ a ∈ L, a ∉ M
  | 0, _, _, _, _, h => by simp [aggrAssertDisjoint64Fuel] at h
  | _ + 1, [], _, _, _, _ => fun _ ha => by cases ha
  | _ + 1, _ :: _, [], _, _, _ => fun _ _ hm => by cases hm
  | fuel + 1, d :: D, g :: G, hsL, hsM, h => by
    simp only [aggrAssertDisjoint64Fuel] at h
    by_cases h0 : aggrAddressOrder64 d g = 0
    · simp only [h0, ↓reduceIte] at h
      have hlt : addr64Key d < addr64Key g := (aggrAddressOrder64_spec d g).1.mp h0
      have ih := aggrAssertDisjoint64Fuel_sound fuel D (g :: G) hsL.2 hsM h
      intro a ha hm
      rcases List.mem_cons.mp ha with rfl | hD
      · rcases List.mem_cons.mp hm with rfl | hG
        · exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hsM.1 a hG))
      · exact ih a hD hm
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : aggrAddressOrder64 d g = 1
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h
        have h2 : aggrAddressOrder64 d g = 2 := order64_eq_two h0 h1
        have hgt : addr64Key g < addr64Key d := (aggrAddressOrder64_spec d g).2.2.mp h2
        have ih := aggrAssertDisjoint64Fuel_sound fuel (d :: D) G hsL hsM.2 h
        intro a ha hm
        rcases List.mem_cons.mp hm with rfl | hG
        · rcases List.mem_cons.mp ha with rfl | hD
          · exact Nat.lt_irrefl _ hgt
          · exact Nat.lt_irrefl _ (Nat.lt_trans hgt (hsL.1 a hD))
        · exact ih a ha hG

theorem aggrAssertDisjoint64_sound {L M : List Addr64} (hsL : StrictSorted64 L)
    (hsM : StrictSorted64 M) (h : aggrAssertDisjoint64 L M = 1) : ∀ a ∈ L, a ∉ M :=
  aggrAssertDisjoint64Fuel_sound _ L M hsL hsM h

theorem aggrAssertDisjointUnion64Fuel_sound : ∀ (fuel : Nat) (L M O : List Addr64),
    StrictSorted64 L → StrictSorted64 M →
    aggrAssertDisjointUnion64Fuel fuel L M O = 1 →
    (∀ a ∈ L, a ∉ M) ∧ (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M)
  | 0, _, _, _, _, _, h => by simp [aggrAssertDisjointUnion64Fuel] at h
  | _ + 1, [], M, O, _, _, h => by
    simp only [aggrAssertDisjointUnion64Fuel] at h
    split_ifs at h with heq
    subst heq
    exact ⟨(fun _ ha => by cases ha), (fun a => by simp)⟩
  | _ + 1, d :: D, [], O, _, _, h => by
    simp only [aggrAssertDisjointUnion64Fuel] at h
    split_ifs at h with heq
    subst heq
    exact ⟨(fun _ _ hm => by cases hm), (fun a => by simp)⟩
  | _ + 1, _ :: _, _ :: _, [], _, _, h => by
    simp [aggrAssertDisjointUnion64Fuel] at h
  | fuel + 1, d :: D, g :: G, o :: O, hsL, hsM, h => by
    simp only [aggrAssertDisjointUnion64Fuel] at h
    by_cases h0 : aggrAddressOrder64 d g = 0
    · simp only [h0, ↓reduceIte] at h
      split_ifs at h with hdo
      subst hdo
      have hlt : addr64Key d < addr64Key g := (aggrAddressOrder64_spec d g).1.mp h0
      obtain ⟨hd, hu⟩ := aggrAssertDisjointUnion64Fuel_sound fuel D (g :: G) O hsL.2 hsM h
      refine ⟨fun a ha hm => ?_, fun a => mem_cons_union_left (hu a)⟩
      rcases List.mem_cons.mp ha with rfl | hD
      · rcases List.mem_cons.mp hm with rfl | hG
        · exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hsM.1 a hG))
      · exact hd a hD hm
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : aggrAddressOrder64 d g = 1
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h
        split_ifs at h with hgo
        subst hgo
        have h2 : aggrAddressOrder64 d g = 2 := order64_eq_two h0 h1
        have hgt : addr64Key g < addr64Key d := (aggrAddressOrder64_spec d g).2.2.mp h2
        obtain ⟨hd, hu⟩ := aggrAssertDisjointUnion64Fuel_sound fuel (d :: D) G O hsL hsM.2 h
        refine ⟨fun a ha hm => ?_, fun a => mem_cons_union_right (hu a)⟩
        rcases List.mem_cons.mp hm with rfl | hG
        · rcases List.mem_cons.mp ha with rfl | hD
          · exact Nat.lt_irrefl _ hgt
          · exact Nat.lt_irrefl _ (Nat.lt_trans hgt (hsL.1 a hD))
        · exact hd a ha hG

theorem aggrAssertDisjointUnion64_sound {L M O : List Addr64} (hsL : StrictSorted64 L)
    (hsM : StrictSorted64 M) (h : aggrAssertDisjointUnion64 L M O = 1) :
    (∀ a ∈ L, a ∉ M) ∧ (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M) :=
  aggrAssertDisjointUnion64Fuel_sound _ L M O hsL hsM h

/-! ## Circuit refinements -/

/-- **`Aggregation::aggr_assert_union`** on represented 64-byte `B2M16` address lists is
`aggrAssertUnion64Fuel` at every fuel above the two input lengths; no allocation. -/
theorem assert_union_refines : ∀ (n : Nat) (L M O : List Addr64)
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y → RepAL64 h O z →
    ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs →
    aggrAssertUnion64Fuel n L M O = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M O x y z r h h' cs hn; omega
  | succ n ih =>
    intro L M O x y z r h h' cs hn hx hy hz ob
    rcases «Aggregation::aggr_assert_union».obs ob with
      ⟨v, cs1, lx, ly, ev, -⟩ | ⟨v, cs1, lx, ly, ev, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, vo, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, n0, n1, eq, e, rec, -⟩
    · obtain rfl := repAL64_nil hx lx
      obtain ⟨hs, rfl⟩ := assert_same_list_refines M hy hz ev
      exact ⟨by simp [aggrAssertUnion64Fuel, hs], rfl⟩
    · obtain rfl := repAL64_nil hy ly
      obtain ⟨hs, rfl⟩ := assert_same_list_refines L hx hz ev
      refine ⟨?_, rfl⟩
      cases L with
      | nil => simp [aggrAssertUnion64Fuel, hs]
      | cons d D => simp [aggrAssertUnion64Fuel, hs]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL64_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order64_eq_zero ho.symm
      obtain ⟨hr, rfl⟩ := address64_eq_refines hd hf eq
      have hdf : d = f := by by_contra hne; rw [hr] at e; simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) Fs (by simp at hn ⊢; omega) hD hy hF rec
      subst hdf
      exact ⟨by simp [aggrAssertUnion64Fuel, hord, hrec], rfl⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL64_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order64_eq_one ho.symm
      obtain ⟨hr, rfl⟩ := address64_eq_refines hd hf eq
      have hdf : d = f := by by_contra hne; rw [hr] at e; simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih D G Fs (by simp at hn ⊢; omega) hD hG hF rec
      subst hdf
      exact ⟨by simp [aggrAssertUnion64Fuel, hord, hrec], rfl⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL64_cons hz lz
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order64_ne (k := 0) (by simpa using n0)
      have h1 := order64_ne (k := 1) (by simpa using n1)
      obtain ⟨hr, rfl⟩ := address64_eq_refines hg hf eq
      have hgf : g = f := by by_contra hne; rw [hr] at e; simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G Fs (by simp at hn ⊢; omega) hx hG hF rec
      subst hgf
      exact ⟨by simp [aggrAssertUnion64Fuel, h0, h1, hrec], rfl⟩

/-- **`aggr_assert_union` is `aggrAssertUnion64`.** -/
theorem assert_union_refines' {L M O : List Addr64} {x y z r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y) (hz : RepAL64 h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs) :
    aggrAssertUnion64 L M O = 1 ∧ h' = h :=
  assert_union_refines _ L M O (by omega) hx hy hz ob

/-- **`Aggregation::aggr_assert_disjoint_union`** on represented 64-byte `B2M16` address lists is
`aggrAssertDisjointUnion64Fuel` at every fuel above the two input lengths; no allocation. -/
theorem assert_disjoint_union_refines : ∀ (n : Nat) (L M O : List Addr64)
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y → RepAL64 h O z →
    ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs →
    aggrAssertDisjointUnion64Fuel n L M O = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M O x y z r h h' cs hn; omega
  | succ n ih =>
    intro L M O x y z r h h' cs hn hx hy hz ob
    rcases «Aggregation::aggr_assert_disjoint_union».obs ob with
      ⟨v, cs1, lx, ly, ev, -⟩ | ⟨v, cs1, lx, ly, ev, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, lx, ly, lz, eo, bad, -⟩ |
      ⟨a, ar, b, br, o, orr, vo, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, n0, n1, eq, e, rec, -⟩
    · obtain rfl := repAL64_nil hx lx
      obtain ⟨hs, rfl⟩ := assert_same_list_refines M hy hz ev
      exact ⟨by simp [aggrAssertDisjointUnion64Fuel, hs], rfl⟩
    · obtain rfl := repAL64_nil hy ly
      obtain ⟨hs, rfl⟩ := assert_same_list_refines L hx hz ev
      refine ⟨?_, rfl⟩
      cases L with
      | nil => simp [aggrAssertDisjointUnion64Fuel, hs]
      | cons d D => simp [aggrAssertDisjointUnion64Fuel, hs]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL64_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order64_eq_zero ho.symm
      obtain ⟨hr, rfl⟩ := address64_eq_refines hd hf eq
      have hdf : d = f := by by_contra hne; rw [hr] at e; simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) Fs (by simp at hn ⊢; omega) hD hy hF rec
      subst hdf
      exact ⟨by simp [aggrAssertDisjointUnion64Fuel, hord, hrec], rfl⟩
    · exact absurd (Value.field.inj bad) (by simp)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL64_cons hz lz
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order64_ne (k := 0) (by simpa using n0)
      have h1 := order64_ne (k := 1) (by simpa using n1)
      obtain ⟨hr, rfl⟩ := address64_eq_refines hg hf eq
      have hgf : g = f := by by_contra hne; rw [hr] at e; simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G Fs (by simp at hn ⊢; omega) hx hG hF rec
      subst hgf
      exact ⟨by simp [aggrAssertDisjointUnion64Fuel, h0, h1, hrec], rfl⟩

/-- **`aggr_assert_disjoint_union` is `aggrAssertDisjointUnion64`.** -/
theorem assert_disjoint_union_refines' {L M O : List Addr64} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hz : RepAL64 h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs) :
    aggrAssertDisjointUnion64 L M O = 1 ∧ h' = h :=
  assert_disjoint_union_refines _ L M O (by omega) hx hy hz ob

/-- **`Aggregation::aggr_assert_disjoint`** on represented 64-byte `B2M16` address lists is
`aggrAssertDisjoint64Fuel` at every fuel above the two lengths; no allocation. -/
theorem assert_disjoint_refines : ∀ (n : Nat) (L M : List Addr64)
    {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y →
    ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs →
    aggrAssertDisjoint64Fuel n L M = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M x y r h h' cs hn; omega
  | succ n ih =>
    intro L M x y r h h' cs hn hx hy ob
    rcases «Aggregation::aggr_assert_disjoint».obs ob with
      ⟨v, lx, ly, -, rfl, -⟩ | ⟨v, lx, ly, -, rfl, -⟩ |
      ⟨a, ar, b, br, m1, cs1, cs2, lx, ly, eo, rec, -⟩ |
      ⟨a, ar, b, br, m1, cs1, lx, ly, eo, bad, -, -, -⟩ |
      ⟨a, ar, b, br, vo, m1, cs1, cs2, lx, ly, eo, n0, n1, rec, -⟩
    · obtain rfl := repAL64_nil hx lx
      exact ⟨by simp [aggrAssertDisjoint64Fuel], rfl⟩
    · obtain rfl := repAL64_nil hy ly
      refine ⟨?_, rfl⟩
      cases L <;> simp [aggrAssertDisjoint64Fuel]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order64_eq_zero ho.symm
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) (by simp at hn ⊢; omega) hD hy rec
      exact ⟨by simp [aggrAssertDisjoint64Fuel, hord, hrec], rfl⟩
    · exact absurd (Value.field.inj bad) (by simp)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order64_ne (k := 0) (by simpa using n0)
      have h1 := order64_ne (k := 1) (by simpa using n1)
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G (by simp at hn ⊢; omega) hx hG rec
      exact ⟨by simp [aggrAssertDisjoint64Fuel, h0, h1, hrec], rfl⟩

/-- **`aggr_assert_disjoint` is `aggrAssertDisjoint64`.** -/
theorem assert_disjoint_refines' {L M : List Addr64} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs) :
    aggrAssertDisjoint64 L M = 1 ∧ h' = h :=
  assert_disjoint_refines _ L M (by omega) hx hy ob

/-- info: 'Refine.Aggregation.assert_union_refines'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_union_refines'

/-- info: 'Refine.Aggregation.assert_disjoint_union_refines'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_disjoint_union_refines'

/-- info: 'Refine.Aggregation.assert_disjoint_refines'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_disjoint_refines'

end Refine.Aggregation
