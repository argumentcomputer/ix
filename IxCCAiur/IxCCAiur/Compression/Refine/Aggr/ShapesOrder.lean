import IxCCAiur.Compression.Refine.Aggr.ShapesRead
import IxCCAiur.Compression.Refine.Aggr.ShapesMeta

/-! # The order of 64-byte `B2M16` addresses (`Refine.Aggregation`)

`Aggregation::aggr_address_order(a, b)` compares two 64-byte `B2M16::Address64Ref` addresses as
sixteen big-endian 32-bit words (`aggr_pack_be4`) via two calls to `Aggregation::aggr_order_8w`:
first the high 32 bytes (`av[0..31]` vs `bv[0..31]`), and if all eight agree (`lo = 1`), the low
32 bytes (`av[32..63]` vs `bv[32..63]`). At the first word that differs it returns `0` if `a`'s
word is smaller (`UInt32::less_than_fields`) and `2` otherwise; `1` when all sixteen agree
(`aggrAddressOrder64`, `address_order_refines`).

`aggr_order_8w` has seventeen evaluation paths, one per word at which the comparison stops and
per answer; `#obs_path_lemmas` proves `order_8w_refines` across all seventeen paths, and
`address_order_refines` composes the two calls directly via `ObsFn.function_inv`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
-- One script closes all seventeen paths of `aggr_order_8w`; a simp lemma is used on some only.
set_option linter.unusedSimpArgs false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate (source)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (byteV)
open Refine.Aggr.B2M16 (Addr64 addr64V RepAddr64 projectValue_addr64V)
open IxVM.Refinement.Ingress (ok_inj obs_find_head obs_find_tail)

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

/-! ## 8-word big-endian ordering (`Aggregation::aggr_order_8w`) -/

/-- Pack four bytes as a big-endian `UInt32`. -/
def packBe4U32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (packBe4 a.toNat b.toNat c.toNat d.toNat)

theorem packBe4U32_toNat (a b c d : UInt8) :
    (packBe4U32 a b c d).toNat = packBe4 a.toNat b.toNat c.toNat d.toNat := by
  unfold packBe4U32
  exact Nat.mod_eq_of_lt (packBe4_lt a b c d)

theorem u32_val (x : UInt32) : ((x.toNat : Nat) : F).val = x.toNat :=
  ZMod.val_natCast_of_lt (lt_of_lt_of_le x.toNat_lt (by decide))

theorem u32_sub_eq_zero (x y : UInt32) :
    ((x.toNat : Nat) : F) - ((y.toNat : Nat) : F) = 0 ↔ x.toNat = y.toNat := by
  rw [sub_eq_zero]
  constructor
  · exact natCast_inj (lt_of_lt_of_le x.toNat_lt (by decide))
      (lt_of_lt_of_le y.toNat_lt (by decide))
  · intro hc; rw [hc]

/-- Eight 32-bit words as a deployed `[Field; 8]` tuple. -/
def words8V (w : Fin 8 → UInt32) : SourceValue F :=
  .tuple [natV (w 0).toNat, natV (w 1).toNat, natV (w 2).toNat, natV (w 3).toNat,
          natV (w 4).toNat, natV (w 5).toNat, natV (w 6).toNat, natV (w 7).toNat]

/-- Lexicographic order of eight 32-bit words (`0` = `<`, `1` = `=`, `2` = `>`). -/
def order8w (a b : Fin 8 → UInt32) : Nat :=
  ordStep (a 0).toNat (b 0).toNat
    (ordStep (a 1).toNat (b 1).toNat
    (ordStep (a 2).toNat (b 2).toNat
    (ordStep (a 3).toNat (b 3).toNat
    (ordStep (a 4).toNat (b 4).toNat
    (ordStep (a 5).toNat (b 5).toNat
    (ordStep (a 6).toNat (b 6).toNat
    (ordStep (a 7).toNat (b 7).toNat 1)))))))

theorem ordStep_le_two {x y k : Nat} (hk : k ≤ 2) : ordStep x y k ≤ 2 := by
  unfold ordStep; split_ifs <;> omega

theorem order8w_le (a b : Fin 8 → UInt32) : order8w a b ≤ 2 := by
  unfold order8w
  repeat' first | apply ordStep_le_two | decide

#obs_path_lemmas «Aggregation::aggr_order_8w».Path order8wPath
  (fun (x y : SourceValue F) (h : Heap F) (r : SourceValue F) (h' : Heap F)
      (_ : List (Call F)) =>
    ∀ aw bw : Fin 8 → UInt32, x = words8V aw → y = words8V bw →
      r = natV (order8w aw bw) ∧ h' = h) by
  intros
  rename_i aw bw hx hy
  subst hx hy
  simp only [words8V, projectValue, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at *
  subst_vars
  repeat consume_obs "UInt32::less_than_fields" with
    obtain ⟨_, _, e1, e2, -, -, e3, rfl⟩ := less_than_fields_refines hcur
    simp only [Value.field.injEq] at e1 e2
    subst e1 e2
  simp only [evalBinOp, Except.ok.injEq] at *
  subst_vars
  simp only [Value.field.injEq, ne_eq, u32_sub_eq_zero, u32_val, one_eq_ite_iff,
    ite_eq_one_iff] at *
  unfold order8w
  simp only [ordStep, *, ↓reduceIte, not_false_eq_true, and_true, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]

/-- **`Aggregation::aggr_order_8w`** compares two 8-word big-endian arrays (`order8w`); no
allocation. -/
theorem order_8w_refines {aw bw : Fin 8 → UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_order_8w" [words8V aw, words8V bw] h r h' cs) :
    r = natV (order8w aw bw) ∧ h' = h :=
  order8wPath.all (words8V aw) (words8V bw) h r h' cs («Aggregation::aggr_order_8w».obs ob)
    aw bw rfl rfl

/-! ## 64-byte `B2M16` address ordering (`Aggregation::aggr_address_order`) -/

/-- The eight big-endian 32-bit words starting at byte offset `off` (`0` or `32`) of a 64-byte
`B2M16` address. -/
def addr64HalfWords (a : Addr64) (off : Nat) (hoff : off + 32 ≤ 64) : Fin 8 → UInt32 :=
  fun i => packBe4U32
    (a[off + 4 * i.val]'(by omega))
    (a[off + 4 * i.val + 1]'(by omega))
    (a[off + 4 * i.val + 2]'(by omega))
    (a[off + 4 * i.val + 3]'(by omega))

/-- Lexicographic big-endian ordering on 64-byte `B2M16` addresses (`0` = `<`, `1` = `=`,
`2` = `>`), matching `Aggregation::aggr_address_order`. -/
def aggrAddressOrder64 (a b : Addr64) : Nat :=
  let lo := order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide))
  if lo = 1 then order8w (addr64HalfWords a 32 (by decide)) (addr64HalfWords b 32 (by decide))
  else lo

theorem aggrAddressOrder64_le (a b : Addr64) : aggrAddressOrder64 a b ≤ 2 := by
  unfold aggrAddressOrder64
  dsimp only
  split_ifs <;> exact order8w_le _ _

local macro "find_loc_ord" : tactic =>
  `(tactic| first | rfl | repeat (first | exact obs_find_head | apply obs_find_tail (by decide)))

private theorem obsVar_ord {locals : Environment F Nat} {name : String} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W [] locals (.var name) h r h' cs) : r = v ∧ h' = h := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨(Prod.mk.inj (Option.some.inj (l.symm.trans hl))).2, rfl⟩

private theorem obsIdxAddr64_ord {locals : Environment F Nat} {name : String} {a : Addr64}
    {i : Nat} (hi : i < 64) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, addr64V a))
    (d : ObsExpr W [] locals (.index (.var name) i) h r h' cs) :
    r = byteV a[i] ∧ h' = h := by
  obtain ⟨_, dv, hpr⟩ := d.index_inv
  obtain ⟨rfl, rfl⟩ := obsVar_ord hl dv
  exact ⟨(ok_inj ((projectValue_addr64V a i hi).symm.trans hpr)).symm, rfl⟩

private theorem obsPackBe4_ord {locals : Environment F Nat} {name : String} {a : Addr64}
    {k : Nat} (hk : k + 3 < 64) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, addr64V a))
    (d : ObsExpr W [] locals
      (.call "Aggregation::aggr_pack_be4" (some [])
        [.index (.var name) k, .index (.var name) (k + 1),
         .index (.var name) (k + 2), .index (.var name) (k + 3)]) h r h' cs) :
    r = natV (packBe4U32 (a[k]'(by omega)) (a[k + 1]'(by omega))
      (a[k + 2]'(by omega)) (a[k + 3]'(by omega))).toNat ∧ h' = h := by
  obtain ⟨_, _, _, _, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl⟩ := obsIdxAddr64_ord (by omega) hl d0
  obtain ⟨rfl, rfl⟩ := obsIdxAddr64_ord (by omega) hl d1
  obtain ⟨rfl, rfl⟩ := obsIdxAddr64_ord (by omega) hl d2
  obtain ⟨rfl, rfl⟩ := obsIdxAddr64_ord (by omega) hl d3
  obtain ⟨hr, hh⟩ := pack_be4_refines evf
  rw [packBe4U32_toNat]
  exact ⟨hr, hh⟩

private theorem obsArray8PackBe4_ord {locals : Environment F Nat} {name : String} {a : Addr64}
    {off : Nat} (hoff : off + 32 ≤ 64) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, addr64V a))
    (d : ObsExpr W [] locals
      (.array
        [.call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) off, .index (.var name) (off + 1),
           .index (.var name) (off + 2), .index (.var name) (off + 3)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 4), .index (.var name) (off + 5),
           .index (.var name) (off + 6), .index (.var name) (off + 7)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 8), .index (.var name) (off + 9),
           .index (.var name) (off + 10), .index (.var name) (off + 11)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 12), .index (.var name) (off + 13),
           .index (.var name) (off + 14), .index (.var name) (off + 15)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 16), .index (.var name) (off + 17),
           .index (.var name) (off + 18), .index (.var name) (off + 19)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 20), .index (.var name) (off + 21),
           .index (.var name) (off + 22), .index (.var name) (off + 23)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 24), .index (.var name) (off + 25),
           .index (.var name) (off + 26), .index (.var name) (off + 27)],
         .call "Aggregation::aggr_pack_be4" (some [])
          [.index (.var name) (off + 28), .index (.var name) (off + 29),
           .index (.var name) (off + 30), .index (.var name) (off + 31)]]) h r h' cs) :
    r = words8V (addr64HalfWords a off hoff) ∧ h' = h := by
  obtain ⟨vs, items, rfl⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, e0, i1, -⟩ := items.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e1, i2, -⟩ := i1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e2, i3, -⟩ := i2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e3, i4, -⟩ := i3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e4, i5, -⟩ := i4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e5, i6, -⟩ := i5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e6, i7, -⟩ := i6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e7, i8, -⟩ := i7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := i8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off) (by omega) hl e0
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 4) (by omega) hl e1
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 8) (by omega) hl e2
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 12) (by omega) hl e3
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 16) (by omega) hl e4
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 20) (by omega) hl e5
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 24) (by omega) hl e6
  obtain ⟨rfl, rfl⟩ := obsPackBe4_ord (k := off + 28) (by omega) hl e7
  exact ⟨rfl, rfl⟩

/-- **`Aggregation::aggr_address_order`** on represented 64-byte `B2M16` addresses is
`aggrAddressOrder64`; no allocation. -/
theorem address_order_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Addr64} (hx : RepAddr64 h a x) (hy : RepAddr64 h b y)
    (ob : ObsFn W "Aggregation::aggr_address_order" [x, y] h r h' cs) :
    r = natV (aggrAddressOrder64 a b) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source)
    MultiStarkSource.Aggregate.Aggregation.aggr_address_order.lookup
    (by simp [MultiStarkSource.Aggregate.Aggregation.aggr_address_order,
      ControlLower.hasControl]) ob
  simp only [MultiStarkSource.Aggregate.Aggregation.aggr_address_order] at d0
  obtain ⟨_, _, _, _, _, dl1, mt1, d1, -⟩ := d0.letValue_inv
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨_, dv1, ld1⟩ := dl1.load_inv
  obtain ⟨rfl, rfl⟩ := obsVar_ord (by find_loc_ord) dv1
  obtain rfl := ok_inj (hx.load.symm.trans ld1)
  obtain ⟨_, _, _, _, _, dl2, mt2, d2, -⟩ := d1.letValue_inv
  obtain rfl := matchPattern_bind_inv mt2
  obtain ⟨_, dv2, ld2⟩ := dl2.load_inv
  obtain ⟨rfl, rfl⟩ := obsVar_ord (by find_loc_ord) dv2
  obtain rfl := ok_inj (hy.load.symm.trans ld2)
  obtain ⟨vlo, _, _, _, _, dlo, mt3, d3, -⟩ := d2.letValue_inv
  obtain rfl := matchPattern_bind_inv mt3
  obtain ⟨_, _, _, _, argsLo, evLo, -⟩ := dlo.call_inv
  rw [instanceName_plain_some] at evLo
  obtain ⟨_, _, _, _, _, rfl, eaLo, aLo1, -⟩ := argsLo.cons_inv
  obtain ⟨_, _, _, _, _, rfl, ebLo, aLo2, -⟩ := aLo1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := aLo2.nil_inv
  obtain ⟨rfl, rfl⟩ := obsArray8PackBe4_ord (off := 0) (by decide) (by find_loc_ord) eaLo
  obtain ⟨rfl, rfl⟩ := obsArray8PackBe4_ord (off := 0) (by decide) (by find_loc_ord) ebLo
  obtain ⟨rfl, rfl⟩ := order_8w_refines evLo
  obtain ⟨sv, _, _, _, _, _, dsc, sel, dbr, -⟩ := d3.matchValue_inv
  obtain ⟨rfl, rfl⟩ := obsVar_ord (by find_loc_ord) dsc
  rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
  · simp only [matchPattern_literal] at mt
    split at mt
    · rename_i heq
      cases mt
      have hlo1 : order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)) = 1 :=
        natCast_inj (lt_of_le_of_lt (order8w_le _ _) (by decide)) (show (1 : Nat) < p by decide)
          (by simpa using heq.symm)
      obtain ⟨_, _, _, _, argsHi, evHi, -⟩ := dbr.call_inv
      rw [instanceName_plain_some] at evHi
      obtain ⟨_, _, _, _, _, rfl, eaHi, aHi1, -⟩ := argsHi.cons_inv
      obtain ⟨_, _, _, _, _, rfl, ebHi, aHi2, -⟩ := aHi1.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := aHi2.nil_inv
      obtain ⟨rfl, rfl⟩ := obsArray8PackBe4_ord (off := 32) (by decide) (by find_loc_ord) eaHi
      obtain ⟨rfl, rfl⟩ := obsArray8PackBe4_ord (off := 32) (by decide) (by find_loc_ord) ebHi
      obtain ⟨hr, hh⟩ := order_8w_refines evHi
      exact ⟨by simp only [aggrAddressOrder64, hlo1, ↓reduceIte, hr], hh⟩
    · cases mt
  · simp only [matchPattern_literal] at nm
    split at nm
    · cases nm
    · rename_i hne
      rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
      · simp only [matchPattern_wildcard, Except.ok.injEq, Option.some.injEq] at mt2
        subst mt2
        obtain ⟨hr, hh⟩ := obsVar_ord (by find_loc_ord) dbr
        have hloNe1 :
            order8w (addr64HalfWords a 0 (by decide)) (addr64HalfWords b 0 (by decide)) ≠ 1 := by
          intro h1
          apply hne
          simp [h1]
        exact ⟨by simp only [aggrAddressOrder64, hloNe1, ↓reduceIte, hr], hh⟩
      · simp [matchPattern_wildcard] at nm2

/-- info: 'Refine.Aggregation.order_8w_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_8w_refines

/-- info: 'Refine.Aggregation.address_order_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_order_refines

end Refine.Aggregation
