import IxCCAiur.Compression.Refine.SysDes.Claims
import IxCCAiur.Compression.Refine.Aggr.B2M16Refines
import IxCCAiur.Compression.Refine.ProofDes.Leaves

/-! The executed entry reads two 64-byte key addresses and two eight-byte
indices. Each address reader returns a typed pointer into the new heap.
The optional hint index is proved separately from the full key-address check. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open B2M16 (RepAddr64 addr64OfList read_address64_refines)

structure EntryLeaves : Prop where
  read_address : ∀ {l : List UInt8} {s addr rest : SourceValue F}
      {h m : Heap F} {cs : List (Call F)},
    Stream h l s →
    ObsFn W "Aggregation::aggr_read_address" [s] h (.tuple [addr, rest]) m cs →
    Heap.Extends h m ∧ 64 ≤ l.length ∧
      RepAddr64 m (addr64OfList (l.take 64)) addr ∧ Stream m (l.drop 64) rest
  read_u64 : ∀ {l : List UInt8} {s w rest : SourceValue F} {h m : Heap F} {cs : List (Call F)},
    Stream h l s → ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) m cs →
    m = h ∧ Stream h (l.drop 8) rest

theorem entryLeaves_closed : EntryLeaves where
  read_address := fun stream read => by
    obtain ⟨ext, len, _, _, eq, rep, tail⟩ := read_address64_refines stream read
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨ext, len, rep, tail⟩
  read_u64 := fun stream read => by
    obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, rfl, hr, tail⟩ :=
      Refine.SysDes.read_u64_obs stream read
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨rfl, by simpa using tail⟩

/-- info: 'Refine.Aggr.entryLeaves_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryLeaves_closed

set_option maxRecDepth 100000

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

/-- info: 'Refine.Aggr.aggr_pack_address_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pack_address_spec

end Refine.Aggr
