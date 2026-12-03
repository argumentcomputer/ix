import IxCCAiur.Compression.Refine.Aggr.ShapesRead
import IxCCAiur.Compression.Refine.Aggr.ShapesMeta

/-! # The order of addresses (`Refine.Aggregation`)

`Aggregation::aggr_address_order(a, b)` compares two addresses as eight big-endian 32-bit words
(`aggr_pack_be4`), word by word: at the first word that differs, `0` if `a`'s is smaller
(`UInt32::less_than_fields`) and `2` otherwise; `1` when all eight agree. It is the mirror's
`aggrAddressOrder` (`address_order_refines`).

The function has seventeen evaluation paths, one per word at which the comparison stops and
per answer. `consume_obs` processes a path's callee derivations one at a time, so that a single
script closes all of them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
-- One script closes all seventeen paths; a simp lemma is used on some of them only.
set_option linter.unusedSimpArgs false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (byteV)

/-! ## The words -/

theorem packBe4_lt (a b c d : UInt8) : packBe4 a.toNat b.toNat c.toNat d.toNat < 4294967296 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  unfold packBe4; omega

theorem packBe4_val (a b c d : UInt8) :
    ((packBe4 a.toNat b.toNat c.toNat d.toNat : Nat) : F).val = packBe4 a.toNat b.toNat c.toNat d.toNat :=
  ZMod.val_natCast_of_lt (lt_of_lt_of_le (packBe4_lt a b c d) (by decide))

theorem packBe4_mod (a b c d : UInt8) :
    packBe4 a.toNat b.toNat c.toNat d.toNat % Aiur.Library.U32.Goldilocks.modulus =
      packBe4 a.toNat b.toNat c.toNat d.toNat :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (packBe4_lt a b c d) (by decide))

theorem packBe4_cast_inj (a b c d e f g k : UInt8) :
    ((packBe4 a.toNat b.toNat c.toNat d.toNat : Nat) : F) =
        ((packBe4 e.toNat f.toNat g.toNat k.toNat : Nat) : F) ↔
      packBe4 a.toNat b.toNat c.toNat d.toNat = packBe4 e.toNat f.toNat g.toNat k.toNat := by
  constructor
  · intro hc
    exact natCast_inj (lt_of_lt_of_le (packBe4_lt a b c d) (by decide))
      (lt_of_lt_of_le (packBe4_lt e f g k) (by decide)) hc
  · intro hc; rw [hc]

theorem packBe4_sub_eq_zero (a b c d e f g k : UInt8) :
    ((packBe4 a.toNat b.toNat c.toNat d.toNat : Nat) : F) -
        ((packBe4 e.toNat f.toNat g.toNat k.toNat : Nat) : F) = 0 ↔
      packBe4 a.toNat b.toNat c.toNat d.toNat = packBe4 e.toNat f.toNat g.toNat k.toNat := by
  rw [sub_eq_zero, packBe4_cast_inj]

/-- **`Aggregation::aggr_pack_be4`** on four bytes is their big-endian value; no allocation. -/
theorem pack_be4_refines {a b c d : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pack_be4" [byteV a, byteV b, byteV c, byteV d] h r h' cs) :
    r = .field ((packBe4 a.toNat b.toNat c.toNat d.toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨x6, y4, x5, m3, x4, y3, x3, m2, x2, y2, y1, m1, c1, c2, c3, c4, t1, o1, t2, o2, o3, t3,
    o4, o5, t4, o6, -⟩ := «Aggregation::aggr_pack_be4».obs ob
  obtain ⟨rfl, rfl, -⟩ := to_field_refines t1
  obtain ⟨rfl, rfl, -⟩ := to_field_refines t2
  obtain ⟨rfl, rfl, -⟩ := to_field_refines t3
  obtain ⟨rfl, rfl, -⟩ := to_field_refines t4
  simp only [evalBinOp, Except.ok.injEq] at o1; subst o1
  simp only [evalBinOp, Except.ok.injEq] at o2; subst o2
  simp only [evalBinOp, Except.ok.injEq] at o3; subst o3
  simp only [evalBinOp, Except.ok.injEq] at o4; subst o4
  simp only [evalBinOp, Except.ok.injEq] at o5; subst o5
  simp only [evalBinOp, Except.ok.injEq] at o6; subst o6
  refine ⟨?_, rfl⟩
  simp only [packBe4]
  push_cast
  ring_nf

/-! ## The comparison -/

/-- One step of the lexicographic comparison: the answer `k` of the remaining words when the
words `x` and `y` agree, otherwise `0` (`x < y`) or `2` (`x > y`). -/
def ordStep (x y k : Nat) : Nat := if x = y then k else if x < y then 0 else 2

/-- One step of `aggrAddressOrder` as written: the word comparison unless it is `1`, otherwise
the answer `k` of the remaining words. -/
def cmpThen (x y k : Nat) : Nat :=
  let c := cmpU32 x y
  if c != 1 then c else k

theorem cmpThen_eq (x y k : Nat) : cmpThen x y k = ordStep x y k := by
  unfold cmpThen cmpU32 ordStep
  by_cases e : x = y
  · simp [e]
  · by_cases l : x < y <;> simp [e, l]

theorem cmp_last (x y : Nat) : cmpU32 x y = ordStep x y 1 := by
  unfold cmpU32 ordStep
  by_cases e : x = y
  · simp [e]
  · by_cases l : x < y <;> simp [e, l]

theorem aggrAddressOrder_cmpThen (d e : DigestBytes) :
    aggrAddressOrder d e =
      cmpThen (packBe4 d.d0.b0 d.d0.b1 d.d0.b2 d.d0.b3) (packBe4 e.d0.b0 e.d0.b1 e.d0.b2 e.d0.b3)
      (cmpThen (packBe4 d.d0.b4 d.d0.b5 d.d0.b6 d.d0.b7) (packBe4 e.d0.b4 e.d0.b5 e.d0.b6 e.d0.b7)
      (cmpThen (packBe4 d.d1.b0 d.d1.b1 d.d1.b2 d.d1.b3) (packBe4 e.d1.b0 e.d1.b1 e.d1.b2 e.d1.b3)
      (cmpThen (packBe4 d.d1.b4 d.d1.b5 d.d1.b6 d.d1.b7) (packBe4 e.d1.b4 e.d1.b5 e.d1.b6 e.d1.b7)
      (cmpThen (packBe4 d.d2.b0 d.d2.b1 d.d2.b2 d.d2.b3) (packBe4 e.d2.b0 e.d2.b1 e.d2.b2 e.d2.b3)
      (cmpThen (packBe4 d.d2.b4 d.d2.b5 d.d2.b6 d.d2.b7) (packBe4 e.d2.b4 e.d2.b5 e.d2.b6 e.d2.b7)
      (cmpThen (packBe4 d.d3.b0 d.d3.b1 d.d3.b2 d.d3.b3) (packBe4 e.d3.b0 e.d3.b1 e.d3.b2 e.d3.b3)
      (cmpU32 (packBe4 d.d3.b4 d.d3.b5 d.d3.b6 d.d3.b7)
        (packBe4 e.d3.b4 e.d3.b5 e.d3.b6 e.d3.b7)))))))) := rfl

/-- `aggrAddressOrder` on two library addresses as eight comparison steps on big-endian words. -/
theorem aggrAddressOrder_addrDB (a b : Address) :
    aggrAddressOrder (addrDB a) (addrDB b) =
      ordStep (packBe4 a[0].toNat a[1].toNat a[2].toNat a[3].toNat)
        (packBe4 b[0].toNat b[1].toNat b[2].toNat b[3].toNat)
      (ordStep (packBe4 a[4].toNat a[5].toNat a[6].toNat a[7].toNat)
        (packBe4 b[4].toNat b[5].toNat b[6].toNat b[7].toNat)
      (ordStep (packBe4 a[8].toNat a[9].toNat a[10].toNat a[11].toNat)
        (packBe4 b[8].toNat b[9].toNat b[10].toNat b[11].toNat)
      (ordStep (packBe4 a[12].toNat a[13].toNat a[14].toNat a[15].toNat)
        (packBe4 b[12].toNat b[13].toNat b[14].toNat b[15].toNat)
      (ordStep (packBe4 a[16].toNat a[17].toNat a[18].toNat a[19].toNat)
        (packBe4 b[16].toNat b[17].toNat b[18].toNat b[19].toNat)
      (ordStep (packBe4 a[20].toNat a[21].toNat a[22].toNat a[23].toNat)
        (packBe4 b[20].toNat b[21].toNat b[22].toNat b[23].toNat)
      (ordStep (packBe4 a[24].toNat a[25].toNat a[26].toNat a[27].toNat)
        (packBe4 b[24].toNat b[25].toNat b[26].toNat b[27].toNat)
      (ordStep (packBe4 a[28].toNat a[29].toNat a[30].toNat a[31].toNat)
        (packBe4 b[28].toNat b[29].toNat b[30].toNat b[31].toNat) 1))))))) := by
  rw [aggrAddressOrder_cmpThen]
  simp only [addrDB, u64OfBytes, cmpThen_eq, cmp_last]

theorem one_eq_ite_iff (c : Prop) [Decidable c] : ((1 : F) = if c then 1 else 0) ↔ c := by
  split_ifs with hc <;> simp [hc]

theorem ite_eq_one_iff (c : Prop) [Decidable c] : ((if c then 1 else 0 : F) = 1) ↔ c := by
  split_ifs with hc <;> simp [hc]

#obs_path_lemmas «Aggregation::aggr_address_order».Path addressOrderPath
  (fun (x y : SourceValue F) (h : Heap F) (r : SourceValue F) (h' : Heap F)
      (_ : List (Call F)) =>
    ∀ d e : DigestBytes, RepAddr h d x → RepAddr h e y →
      r = natV (aggrAddressOrder d e) ∧ h' = h) by
  intros
  rename_i d e hx hy
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  have la := IxVM.Refinement.Lib.load_addr ha
  have lb := IxVM.Refinement.Lib.load_addr hb
  obtain rfl := la _ (by assumption)
  obtain rfl := lb _ (by assumption)
  clear la lb ha hb
  subst_vars
  simp (config := { maxSteps := 4000000 }) only [projectValue, IxVM.Refinement.Lib.addrCell,
    List.getElem?_cons_succ,
    List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at *
  subst_vars
  repeat consume_obs "Aggregation::aggr_pack_be4" with obtain ⟨rfl, rfl⟩ := pack_be4_refines hcur
  repeat consume_obs "UInt32::less_than_fields" with
    obtain ⟨_, _, e1, e2, -, -, e3, rfl⟩ := less_than_fields_refines hcur
    simp only [Value.field.injEq] at e1 e2
    subst e1 e2
  simp only [evalBinOp, Except.ok.injEq] at *
  subst_vars
  simp only [Value.field.injEq, ne_eq, packBe4_sub_eq_zero, packBe4_val, one_eq_ite_iff,
    ite_eq_one_iff] at *
  rw [aggrAddressOrder_addrDB]
  simp only [ordStep, *, ↓reduceIte, not_false_eq_true, and_true, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]

/-- **`Aggregation::aggr_address_order`** on represented addresses is the mirror's
`aggrAddressOrder`; no allocation. -/
theorem address_order_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {d e : DigestBytes} (hx : RepAddr h d x) (hy : RepAddr h e y)
    (ob : ObsFn W "Aggregation::aggr_address_order" [x, y] h r h' cs) :
    r = natV (aggrAddressOrder d e) ∧ h' = h :=
  addressOrderPath.all x y h r h' cs («Aggregation::aggr_address_order».obs ob) d e hx hy

end Refine.Aggregation
