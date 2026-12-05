import IxCCAiur.Compression.Refine.Aggr.Entry
import IxCCAiur.Compression.Refine.Aggr.ShapesHash
import IxCCAiur.Compression.Refine.Aggr.ShapesParse
import IxCCAiur.Compression.Refine.SysDes.Claims
import Ix.Cert.MultiStarkSource.Mmcs
import IxVMRefinement.Claim.Decode

/-! # Unconditional closure of `Refine.Aggr.EntryLeaves` (`Refine.Aggr.EntryLeavesClosed`)

Discharges both blob-reader leaves of `Refine.Aggr.EntryLeaves` (`Aggr/Entry.lean`):

* `read_pack_address`: `Aggregation::aggr_read_address` followed by `Aggregation::aggr_pack_address`
  in any extending heap yields `wordsV (addrWords (l.take 32))` and `Stream m (l.drop 32) rest`.
* `read_u64`: `ProofDeserialize::read_u64` consumes 8 bytes from a stream without mutating the heap. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_cons_inv stream_mono)
open MultiStarkSource.Aggregate.Field (Pure pure_var pure_index)
open MultiStarkSource.Aggregate.Mmcs (pureArgs_nil pureArgs_cons pure_array pure_fromBytes)

private theorem pack_word_bytes {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake3::pack_word" [IxVM.Refinement.Ingress.w4 b0 b1 b2 b3] h r h') :
    r = natV (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) ∧
    h' = h := by
  obtain ⟨cs, ob⟩ :=
    (MultiStarkSource.Transfer.EvalFn.transfer Refine.Aggregation.packDigest_agree ev
      (by decide +kernel)).observe
  obtain ⟨cs4, v7, m9, cs17, ev19, ev6, _⟩ := IxVM.Refinement.Obs.«Blake3::pack_word».obs ob
  obtain ⟨rfl, rfl, _⟩ := IxVM.Refinement.Obs.«UInt32::compact_field».obs ev6
  obtain ⟨hr, rfl⟩ :=
    IxVM.Refinement.Ingress.u32_compact (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) ev19
  rw [hr, Aiur.Library.Blake3.wordOfBytes_toNat]
  exact ⟨rfl, rfl⟩

private theorem pure_pack_word {locals : Environment F Nat} {e : Generic.Expr F}
    {b0 b1 b2 b3 : UInt8} (p : Pure locals e (IxVM.Refinement.Ingress.w4 b0 b1 b2 b3)) :
    Pure locals (.call "Blake3::pack_word" (some []) [e])
      (natV (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)) := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p d1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  exact pack_word_bytes callee

private theorem addr_bytes_getElem? (a : Aiur.Library.Bytes.Address) (i : Nat) (hi : i < 32) :
    (a.toList.map fun b => (Value.field (b.toNat : F) : SourceValue F))[i]? =
      some (IxVM.Refinement.Ingress.bv a[i]) := by
  have hlen : (a.toList.map fun b => (Value.field (b.toNat : F) : SourceValue F)).length = 32 := by
    simp
  rw [List.getElem?_eq_getElem (by omega)]
  simp [IxVM.Refinement.Ingress.bv, Vector.getElem_toList]

private theorem aggr_pack_address_spec {a : Aiur.Library.Bytes.Address} {addr r : SourceValue F}
    {h h' : Heap F}
    (ha : Aiur.Library.Bytes.RepAddressRef Refine.Aggregation.addrTy h a addr)
    (ev : EvalFn W "Aggregation::aggr_pack_address" [addr] h r h') :
    r = wordsV (addrWords a.toList) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Aggregation.aggr_pack_address.lookup
    (by simp [MultiStarkSource.Aggregate.Aggregation.aggr_pack_address, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Aggregation.aggr_pack_address] at body
  obtain ⟨v0, m1, bs, d0, mt0, d1⟩ := body.letValue_inv
  obtain ⟨pv, d0v, hld⟩ := d0.load_inv
  obtain ⟨l0, rfl⟩ := d0v.var_inv
  simp at l0; subst l0
  obtain ⟨idx, raw, hptr, hget, hraw⟩ := ha
  subst hptr
  have hva : raw = .tuple (a.toList.map fun b => .field (b.toNat : F)) := hraw
  subst hva
  have hty : Value.type (.tuple (a.toList.map fun b => (Value.field (b.toNat : F) : SourceValue F))) =
      Refine.Aggregation.addrTy := by
    simp only [Value.type, Refine.Aggregation.addrTy, List.map_map, Function.comp_def,
      List.map_const', Vector.length_toList]
  have hldEq : loadValue m1 (.ptr Refine.Aggregation.addrTy idx) =
      .ok (.tuple (a.toList.map fun b => .field (b.toNat : F))) := by
    simp [loadValue, hget, hty, bind, Except.bind, pure, Except.pure]
  rw [hldEq] at hld
  cases hld
  have hmt := matchPattern_bind_inv mt0; subst hmt
  have hidx : ∀ (i : Nat) (hi : i < 32),
      Pure [("a", .tuple (a.toList.map fun b => .field (b.toNat : F))),
            ("addr", .ptr Refine.Aggregation.addrTy idx)]
        (.index (.var "a") i) (IxVM.Refinement.Ingress.bv a[i]) := fun i hi =>
    pure_index (pure_var (by simp)) (addr_bytes_getElem? a i hi)
  have pw : ∀ (k : Nat) (hk : 4 * k + 3 < 32),
      Pure [("a", .tuple (a.toList.map fun b => .field (b.toNat : F))),
            ("addr", .ptr Refine.Aggregation.addrTy idx)]
        (.call "Blake3::pack_word" (some [])
          [.call "UInt32::from_bytes" (some [])
            [.array [.index (.var "a") (4 * k), .index (.var "a") (4 * k + 1),
                     .index (.var "a") (4 * k + 2), .index (.var "a") (4 * k + 3)]]])
        (natV (a[4 * k].toNat + 256 * a[4 * k + 1].toNat +
          65536 * a[4 * k + 2].toNat + 16777216 * a[4 * k + 3].toNat)) := fun k hk =>
    pure_pack_word (pure_fromBytes (pure_array <|
      pureArgs_cons (hidx (4 * k) (by omega)) <|
      pureArgs_cons (hidx (4 * k + 1) (by omega)) <|
      pureArgs_cons (hidx (4 * k + 2) (by omega)) <|
      pureArgs_cons (hidx (4 * k + 3) (by omega)) <|
      pureArgs_nil _))
  obtain ⟨rfl, rfl⟩ := (pure_array <|
    pureArgs_cons (pw 0 (by omega)) <|
    pureArgs_cons (pw 1 (by omega)) <|
    pureArgs_cons (pw 2 (by omega)) <|
    pureArgs_cons (pw 3 (by omega)) <|
    pureArgs_cons (pw 4 (by omega)) <|
    pureArgs_cons (pw 5 (by omega)) <|
    pureArgs_cons (pw 6 (by omega)) <|
    pureArgs_cons (pw 7 (by omega)) <|
    pureArgs_nil _) (by simpa using d1)
  refine ⟨?_, rfl⟩
  have hgetD : ∀ (i : Nat) (hi : i < 32), a.toList.getD i 0 = a[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem (by simp; omega : i < a.toList.length),
      Vector.getElem_toList]
  simp only [wordsV, addrWords]
  repeat rw [hgetD _ (by decide)]

/-- **Unconditional inhabitant of `Refine.Aggr.EntryLeaves`**: discharges both
`read_pack_address` and `read_u64` with zero open assumptions. -/
theorem entryLeaves_closed : EntryLeaves where
  read_pack_address := fun hs ob1 ext ob2 => by
    obtain ⟨b0, s0, b1, s1, b2, s2, b3, s3, b4, s4, b5, s5, b6, s6, b7, s7, b8, s8, b9, s9,
      b10, s10, b11, s11, b12, s12, b13, s13, b14, s14, b15, s15, b16, s16, b17, s17, b18, s18,
      b19, s19, b20, s20, b21, s21, b22, s22, b23, s23, b24, s24, b25, s25, b26, s26, b27, s27,
      b28, s28, b29, s29, b30, s30, b31, s31, m, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
      l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29,
      l30, l31, hr, hm, rfl, -⟩ := MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_read_address».obs ob1
    obtain ⟨x0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨x1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨x2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨x3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain ⟨x4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
    obtain ⟨x5, t5, rfl, rfl, q5⟩ := stream_cons_inv q4 l5
    obtain ⟨x6, t6, rfl, rfl, q6⟩ := stream_cons_inv q5 l6
    obtain ⟨x7, t7, rfl, rfl, q7⟩ := stream_cons_inv q6 l7
    obtain ⟨x8, t8, rfl, rfl, q8⟩ := stream_cons_inv q7 l8
    obtain ⟨x9, t9, rfl, rfl, q9⟩ := stream_cons_inv q8 l9
    obtain ⟨x10, t10, rfl, rfl, q10⟩ := stream_cons_inv q9 l10
    obtain ⟨x11, t11, rfl, rfl, q11⟩ := stream_cons_inv q10 l11
    obtain ⟨x12, t12, rfl, rfl, q12⟩ := stream_cons_inv q11 l12
    obtain ⟨x13, t13, rfl, rfl, q13⟩ := stream_cons_inv q12 l13
    obtain ⟨x14, t14, rfl, rfl, q14⟩ := stream_cons_inv q13 l14
    obtain ⟨x15, t15, rfl, rfl, q15⟩ := stream_cons_inv q14 l15
    obtain ⟨x16, t16, rfl, rfl, q16⟩ := stream_cons_inv q15 l16
    obtain ⟨x17, t17, rfl, rfl, q17⟩ := stream_cons_inv q16 l17
    obtain ⟨x18, t18, rfl, rfl, q18⟩ := stream_cons_inv q17 l18
    obtain ⟨x19, t19, rfl, rfl, q19⟩ := stream_cons_inv q18 l19
    obtain ⟨x20, t20, rfl, rfl, q20⟩ := stream_cons_inv q19 l20
    obtain ⟨x21, t21, rfl, rfl, q21⟩ := stream_cons_inv q20 l21
    obtain ⟨x22, t22, rfl, rfl, q22⟩ := stream_cons_inv q21 l22
    obtain ⟨x23, t23, rfl, rfl, q23⟩ := stream_cons_inv q22 l23
    obtain ⟨x24, t24, rfl, rfl, q24⟩ := stream_cons_inv q23 l24
    obtain ⟨x25, t25, rfl, rfl, q25⟩ := stream_cons_inv q24 l25
    obtain ⟨x26, t26, rfl, rfl, q26⟩ := stream_cons_inv q25 l26
    obtain ⟨x27, t27, rfl, rfl, q27⟩ := stream_cons_inv q26 l27
    obtain ⟨x28, t28, rfl, rfl, q28⟩ := stream_cons_inv q27 l28
    obtain ⟨x29, t29, rfl, rfl, q29⟩ := stream_cons_inv q28 l29
    obtain ⟨x30, t30, rfl, rfl, q30⟩ := stream_cons_inv q29 l30
    obtain ⟨x31, t31, rfl, rfl, q31⟩ := stream_cons_inv q30 l31
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl⟩ := hr
    subst hm
    let a := Refine.Aggregation.addrOf x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    obtain ⟨hr2, -⟩ := aggr_pack_address_spec (a := a)
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ Refine.Aggregation.addrTy ext
        ⟨_, _, by simp [Refine.Aggregation.addrTy, Value.type, IxVM.Refinement.Ingress.bv],
          List.getElem?_concat_length,
          by simp [Aiur.Library.Bytes.RepAddress, a, Refine.Aggregation.addrOf,
            IxVM.Refinement.Ingress.bv]⟩)
      ob2.erase
    exact ⟨by simpa [a, Refine.Aggregation.addrOf] using hr2,
      by simpa using stream_mono (Heap.Extends.snoc _ _) q31⟩
  read_u64 := fun hs ob => by
    obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', q, rfl, hr, hq⟩ :=
      Refine.SysDes.read_u64_obs hs ob
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨Heap.Extends.refl _, by simpa using hq⟩

/-- info: 'Refine.Aggr.entryLeaves_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryLeaves_closed

end Refine.Aggr
