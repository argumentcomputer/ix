import IxCCAiur.Compression.Refine.Aggr.Entry
import IxCCAiur.Compression.Refine.Aggr.ShapesParse
import IxCCAiur.Compression.Refine.SysDes.Claims

/-! # Unconditional closure of `Refine.Aggr.EntryLeaves` (`Refine.Aggr.EntryLeavesClosed`)

Discharges both 64-byte `B2M16` blob-reader leaves of `Refine.Aggr.EntryLeaves`
(`Aggr/Entry.lean`), and refines `Aggregation::aggr_pack_address` on 64-byte addresses:

* `read_address`: `Aggregation::aggr_read_address` reads 64 bytes into a `RepAddr64` pointer
  and returns `Stream m (l.drop 64) rest` (`Refine.Aggr.B2M16.read_address64_refines`).
* `read_u64`: `ProofDeserialize::read_u64` consumes 8 bytes from a stream without mutating the
  heap (`Refine.SysDes.read_u64_obs`).
* `aggr_pack_address_spec`: `Aggregation::aggr_pack_address` packs bytes `0..31` of a
  `RepAddr64` address into `wordsV (addrWords a.toList)` without mutating the heap. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 addr64V projectValue_addr64V read_address64_refines)
open Refine.Aggr.Blake2b512 (u8_toField_w)
open IxVM.Refinement.Ingress (bv ok_inj binop_add binop_mul)

private theorem pack_le4_spec {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pack_le4" [bv b0, bv b1, bv b2, bv b3] h r h' cs) :
    r = natV (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := MultiStarkSource.Aggregate.source)
    MultiStarkSource.Aggregate.Aggregation.aggr_pack_le4.lookup
    (by simp [MultiStarkSource.Aggregate.Aggregation.aggr_pack_le4, ControlLower.hasControl]) ob
  simp only [MultiStarkSource.Aggregate.Aggregation.aggr_pack_le4] at d0
  have htf : ∀ {nm : String} {b : UInt8} {v : SourceValue F} {m m' : Heap F} {c : List (Call F)},
      List.find? (fun x => x.1 == nm) [("b0", bv b0), ("b1", bv b1), ("b2", bv b2), ("b3", bv b3)] =
        some (nm, bv b) →
      ObsExpr W [] [("b0", bv b0), ("b1", bv b1), ("b2", bv b2), ("b3", bv b3)]
        (.call "UInt8::to_field" (some []) [.var nm]) m v m' c →
      v = .field (b.toNat : F) ∧ m' = m := by
    intro nm b v m m' c hfind dc
    obtain ⟨_, _, _, _, dargs, evf, -⟩ := dc.call_inv
    rw [instanceName_plain_some] at evf
    obtain ⟨_, _, _, _, _, rfl, dvar, dnil, -⟩ := dargs.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := dnil.nil_inv
    obtain ⟨lv, rfl, rfl⟩ := dvar.var_inv
    obtain rfl := (Prod.mk.inj (Option.some.inj (lv.symm.trans hfind))).2
    exact u8_toField_w evf
  obtain ⟨_, _, _, _, _, da3, dm3, opA3, -⟩ := d0.binary_inv
  obtain ⟨_, _, _, _, _, da2, dm2, opA2, -⟩ := da3.binary_inv
  obtain ⟨_, _, _, _, _, dt0, dm1, opA1, -⟩ := da2.binary_inv
  obtain ⟨rfl, rfl⟩ := htf (nm := "b0") (b := b0) rfl dt0
  obtain ⟨_, _, _, _, _, dl1, dt1, opM1, -⟩ := dm1.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl1.literal_inv
  obtain ⟨rfl, rfl⟩ := htf (nm := "b1") (b := b1) rfl dt1
  obtain rfl := binop_mul opM1
  obtain rfl := binop_add opA1
  obtain ⟨_, _, _, _, _, dl2, dt2, opM2, -⟩ := dm2.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl2.literal_inv
  obtain ⟨rfl, rfl⟩ := htf (nm := "b2") (b := b2) rfl dt2
  obtain rfl := binop_mul opM2
  obtain rfl := binop_add opA2
  obtain ⟨_, _, _, _, _, dl3, dt3, opM3, -⟩ := dm3.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl3.literal_inv
  obtain ⟨rfl, rfl⟩ := htf (nm := "b3") (b := b3) rfl dt3
  obtain rfl := binop_mul opM3
  obtain rfl := binop_add opA3
  refine ⟨?_, rfl⟩
  simp only [natV, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- `Aggregation::aggr_pack_address` packs bytes `0..31` of a 64-byte `B2M16` address as eight
little-endian 32-bit field words (`wordsV (addrWords a.toList)`), without allocating. -/
theorem aggr_pack_address_spec {a : Addr64} {addr r : SourceValue F} {h h' : Heap F}
    (ha : RepAddr64 h a addr)
    (ev : EvalFn W "Aggregation::aggr_pack_address" [addr] h r h') :
    r = wordsV (addrWords a.toList) ∧ h' = h := by
  obtain ⟨cs, ob⟩ := ev.observe
  have d0 := ObsFn.function_inv (s := MultiStarkSource.Aggregate.source)
    MultiStarkSource.Aggregate.Aggregation.aggr_pack_address.lookup
    (by simp [MultiStarkSource.Aggregate.Aggregation.aggr_pack_address, ControlLower.hasControl]) ob
  simp only [MultiStarkSource.Aggregate.Aggregation.aggr_pack_address] at d0
  obtain ⟨_, _, _, _, _, dl, mt, d1, -⟩ := d0.letValue_inv
  obtain rfl := matchPattern_bind_inv mt
  obtain ⟨_, dv, ld⟩ := dl.load_inv
  obtain ⟨l0, rfl, rfl⟩ := dv.var_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj l0)).2
  obtain rfl := ok_inj (ha.load.symm.trans ld)
  have hidx : ∀ (i : Nat) (hi : i < 64) {v : SourceValue F} {m m' : Heap F} {c : List (Call F)},
      ObsExpr W [] [("a", addr64V a), ("addr", addr)] (.index (.var "a") i) m v m' c →
      v = bv a[i] ∧ m' = m := by
    intro i hi v m m' c di
    obtain ⟨_, dvar, hpr⟩ := di.index_inv
    obtain ⟨lv, rfl, rfl⟩ := dvar.var_inv
    obtain rfl := (Prod.mk.inj (Option.some.inj lv)).2
    exact ⟨ok_inj ((projectValue_addr64V a i hi).symm.trans hpr) |>.symm, rfl⟩
  have hpack : ∀ (k : Nat) (hk : 4 * k + 3 < 64) {v : SourceValue F} {m m' : Heap F}
      {c : List (Call F)},
      ObsExpr W [] [("a", addr64V a), ("addr", addr)]
        (.call "Aggregation::aggr_pack_le4" (some [])
          [.index (.var "a") (4 * k), .index (.var "a") (4 * k + 1),
           .index (.var "a") (4 * k + 2), .index (.var "a") (4 * k + 3)])
        m v m' c →
      v = natV ((a[4 * k]'(by omega)).toNat + 256 * (a[4 * k + 1]'(by omega)).toNat +
        65536 * (a[4 * k + 2]'(by omega)).toNat + 16777216 * (a[4 * k + 3]'(by omega)).toNat) ∧
      m' = m := by
    intro k hk v m m' c dc
    obtain ⟨_, _, _, _, dargs, evf, -⟩ := dc.call_inv
    rw [instanceName_plain_some] at evf
    obtain ⟨_, _, _, _, _, rfl, d0', a1, -⟩ := dargs.cons_inv
    obtain ⟨_, _, _, _, _, rfl, d1', a2, -⟩ := a1.cons_inv
    obtain ⟨_, _, _, _, _, rfl, d2', a3, -⟩ := a2.cons_inv
    obtain ⟨_, _, _, _, _, rfl, d3', a4, -⟩ := a3.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
    obtain ⟨rfl, rfl⟩ := hidx (4 * k) (by omega) d0'
    obtain ⟨rfl, rfl⟩ := hidx (4 * k + 1) (by omega) d1'
    obtain ⟨rfl, rfl⟩ := hidx (4 * k + 2) (by omega) d2'
    obtain ⟨rfl, rfl⟩ := hidx (4 * k + 3) (by omega) d3'
    exact pack_le4_spec evf
  obtain ⟨vs, darr, rfl⟩ := d1.array_inv
  obtain ⟨_, _, _, _, _, rfl, e0, a1, -⟩ := darr.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := hpack 0 (by decide) e0
  obtain ⟨rfl, rfl⟩ := hpack 1 (by decide) e1
  obtain ⟨rfl, rfl⟩ := hpack 2 (by decide) e2
  obtain ⟨rfl, rfl⟩ := hpack 3 (by decide) e3
  obtain ⟨rfl, rfl⟩ := hpack 4 (by decide) e4
  obtain ⟨rfl, rfl⟩ := hpack 5 (by decide) e5
  obtain ⟨rfl, rfl⟩ := hpack 6 (by decide) e6
  obtain ⟨rfl, rfl⟩ := hpack 7 (by decide) e7
  refine ⟨?_, rfl⟩
  have hgetD : ∀ (i : Nat) (hi : i < 64), a.toList.getD i 0 = a[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem (by simp; omega : i < a.toList.length),
      Vector.getElem_toList]
  simp only [wordsV, addrWords]
  repeat rw [hgetD _ (by decide)]

/-- **Unconditional inhabitant of `Refine.Aggr.EntryLeaves`**: discharges both
`read_address` and `read_u64` with zero open assumptions. -/
theorem entryLeaves_closed : EntryLeaves where
  read_address := fun hs ob => by
    obtain ⟨ext, h64, av, restV, hr, hrep, hst⟩ := read_address64_refines hs ob
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨ext, h64, hrep, hst⟩
  read_u64 := fun hs ob => by
    obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', q, rfl, hr, hq⟩ :=
      Refine.SysDes.read_u64_obs hs ob
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨Heap.Extends.refl _, by simpa using hq⟩

/-- info: 'Refine.Aggr.aggr_pack_address_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pack_address_spec

/-- info: 'Refine.Aggr.entryLeaves_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryLeaves_closed

end Refine.Aggr
