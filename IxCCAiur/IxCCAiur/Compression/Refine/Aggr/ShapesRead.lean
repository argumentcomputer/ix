import IxCCAiur.Compression.Refine.Aggr.ShapesHash
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MLib
import Ix.Cert.MultiStarkSource.Sample
import IxVM_A_Refinement.Lib.Words

/-! # Bytes, addresses and digests in `Aggregation` (`Refine.Aggregation`)

The leaf functions the shapes are built from, against the mirror:

* `address_eq_refines`: `Bytes::address_eq` on two represented addresses is `digestBytesEq`;
* `less_than_fields_refines`: `UInt32::less_than_fields` (moved from IxVM's world, the two
  programs share the `UInt32` library);
* `read_byte_refines`: `Aggregation::aggr_read_byte` takes the first byte of a stream (the
  mirror's `readU8`);
* `assert_digest_refines`: `Aggregation::aggr_assert_digest` on two packed digests of canonical
  words is `digest32WordsEq … = 1`;
* `opt_address_eq_refines`, `assert_same_context_base_refines`: equality of optional addresses
  and of claim contexts (`optAddrEq`, `aggrAssertSameContextBase`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate.Obs
open WireBridge (ofBytes)

/-! ## Moving library derivations to IxVM's world -/

/-- A derivation of a function both worlds agree on is an observed one in IxVM's world. -/
theorem obs_toIxVM {S : List String}
    (ag : Agree W IxVM_A.source.world (· ∈ S)) {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} (hn : name ∈ S)
    (ob : ObsFn W name args h r h' cs) :
    ∃ cs', ObsFn IxVM_A.source.world name args h r h' cs' :=
  (EvalFn.transfer ag ob.erase hn).observe

/-- A derivation of a function both worlds agree on is an observed one in the standalone BLAKE3 world. -/
theorem obs_toBlake3 {S : List String}
    (ag : Agree W IxVM_A_Refinement.Blake3World.source.world (· ∈ S)) {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hn : name ∈ S) (ob : ObsFn W name args h r h' cs) :
    ∃ cs', ObsFn IxVM_A_Refinement.Blake3World.source.world name args h r h' cs' :=
  (EvalFn.transfer ag ob.erase hn).observe

/-- The functions `Bytes::address_eq` reaches. -/
def addressEqNames : List String := multistark_closure% "Bytes::address_eq"

theorem addressEq_agree : Agree W IxVM_A_Refinement.Blake3World.source.world (· ∈ addressEqNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- The functions `UInt32::less_than_fields` reaches. -/
def lessThanNames : List String := multistark_closure% "UInt32::less_than_fields"

theorem lessThan_agree : Agree W IxVM_A.source.world (· ∈ lessThanNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-! ## Equality and order of field elements -/

theorem natV_ite (c : Prop) [Decidable c] :
    natV (if c then 1 else 0) = .field (if c then 1 else 0) := by
  split_ifs <;> simp

/-- **`Bytes::address_eq`** on represented addresses is the mirror's `digestBytesEq`; no
allocation. -/
theorem address_eq_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {d e : DigestBytes} (hx : RepAddr h d x) (hy : RepAddr h e y)
    (ob : ObsFn W "Bytes::address_eq" [x, y] h r h' cs) :
    r = natV (digestBytesEq d e) ∧ h' = h := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  obtain ⟨cs', ob'⟩ := obs_toBlake3 addressEq_agree (by decide +kernel) ob
  obtain ⟨hr, hh⟩ := IxVM.Refinement.Lib.address_eq_spec ob' ha hb
  refine ⟨?_, hh⟩
  rw [hr, digestBytesEq_addrDB, natV_ite]

/-- **`UInt32::less_than_fields`**: both arguments below `2^32`, `1` exactly when the first is
smaller; no allocation. -/
theorem less_than_fields_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt32::less_than_fields" [x, y] h r h' cs) :
    ∃ a b : F, x = .field a ∧ y = .field b ∧ a.val < 4294967296 ∧ b.val < 4294967296 ∧
      r = .field (if a.val < b.val then 1 else 0) ∧ h' = h := by
  obtain ⟨cs', ob'⟩ := obs_toIxVM lessThan_agree (by decide +kernel) ob
  exact IxVM.Refinement.Lib.less_than_fields_spec ob'

/-- **`UInt8::to_field`** is the identity; no allocation. -/
theorem to_field_refines {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h ∧ cs = [] := by
  obtain ⟨rfl, rfl, rfl⟩ := «UInt8::to_field».obs ob
  exact ⟨rfl, rfl, rfl⟩

/-! ## Reading a byte -/

/-- **`Aggregation::aggr_read_byte`** takes the first byte of a stream; no allocation. -/
theorem read_byte_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : MultiStarkSource.Aggregate.Leaf.Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_byte" [s] h r h' cs) :
    h' = h ∧ cs = [] ∧ ∃ (b : UInt8) (l' : List UInt8) (rest : SourceValue F),
      l = b :: l' ∧ r = .tuple [MultiStarkSource.Aggregate.Leaf.byteV b, rest] ∧
      MultiStarkSource.Aggregate.Leaf.Stream h l' rest := by
  obtain ⟨xb, xr, ld, rfl, rfl, rfl⟩ := «Aggregation::aggr_read_byte».obs ob
  obtain ⟨b, l', rfl, rfl, hl'⟩ := MultiStarkSource.Aggregate.Sample.stream_cons_inv hs ld
  exact ⟨rfl, rfl, b, l', xr, rfl, rfl, hl'⟩

/-! ## Packed digests -/

/-- The eight words of a packed digest are canonical field elements. -/
def DigestCanon (w : Digest32Words) : Prop :=
  Canon w.w0 ∧ Canon w.w1 ∧ Canon w.w2 ∧ Canon w.w3 ∧ Canon w.w4 ∧ Canon w.w5 ∧ Canon w.w6 ∧
    Canon w.w7

theorem project_digestWV (w : Digest32Words) :
    projectValue (digestWV w) 0 = .ok (natV w.w0) ∧ projectValue (digestWV w) 1 = .ok (natV w.w1) ∧
    projectValue (digestWV w) 2 = .ok (natV w.w2) ∧ projectValue (digestWV w) 3 = .ok (natV w.w3) ∧
    projectValue (digestWV w) 4 = .ok (natV w.w4) ∧ projectValue (digestWV w) 5 = .ok (natV w.w5) ∧
    projectValue (digestWV w) 6 = .ok (natV w.w6) ∧ projectValue (digestWV w) 7 = .ok (natV w.w7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem natV_inj {a b : Nat} (ha : Canon a) (hb : Canon b) (e : natV a = natV b) : a = b :=
  natCast_inj ha hb (Value.field.inj e)

theorem eq_one_of_natV {n : Nat} (hn : n = 0 ∨ n = 1) (e : natV n = .field 1) : n = 1 := by
  rcases hn with rfl | rfl
  · exact absurd (Value.field.inj e) (by simp)
  · rfl

theorem digestBytesEq_01 (d e : DigestBytes) : digestBytesEq d e = 0 ∨ digestBytesEq d e = 1 := by
  rw [digestBytesEq_eq]; split_ifs <;> simp

/-- **`Aggregation::aggr_assert_digest`** on two packed digests of canonical words: they are
equal (`digest32WordsEq = 1`); no allocation. -/
theorem assert_digest_refines {a b : Digest32Words} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ha : DigestCanon a) (hb : DigestCanon b)
    (ob : ObsFn W "Aggregation::aggr_assert_digest" [digestWV a, digestWV b] h r h' cs) :
    digest32WordsEq a b = 1 ∧ a = b ∧ r = .tuple [] ∧ h' = h ∧ cs = [] := by
  obtain ⟨v0, w0, v1, w1, v2, w2, v3, w3, v4, w4, v5, w5, v6, w6, v7, w7, p0, q0, e0, p1, q1, e1,
    p2, q2, e2, p3, q3, e3, p4, q4, e4, p5, q5, e5, p6, q6, e6, p7, q7, e7, rfl, rfl, rfl⟩ :=
    «Aggregation::aggr_assert_digest».obs ob
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := project_digestWV a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := project_digestWV b
  rw [a0] at p0; rw [a1] at p1; rw [a2] at p2; rw [a3] at p3
  rw [a4] at p4; rw [a5] at p5; rw [a6] at p6; rw [a7] at p7
  rw [b0] at q0; rw [b1] at q1; rw [b2] at q2; rw [b3] at q3
  rw [b4] at q4; rw [b5] at q5; rw [b6] at q6; rw [b7] at q7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  cases q0; cases q1; cases q2; cases q3; cases q4; cases q5; cases q6; cases q7
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
  have hab : a = b := by
    obtain ⟨_, _, _, _, _, _, _, _⟩ := a
    obtain ⟨_, _, _, _, _, _, _, _⟩ := b
    simp only [Digest32Words.mk.injEq]
    exact ⟨natV_inj ha0 hb0 e0, natV_inj ha1 hb1 e1, natV_inj ha2 hb2 e2, natV_inj ha3 hb3 e3,
      natV_inj ha4 hb4 e4, natV_inj ha5 hb5 e5, natV_inj ha6 hb6 e6, natV_inj ha7 hb7 e7⟩
  subst hab
  exact ⟨by simp [digest32WordsEq], rfl, rfl, rfl, rfl⟩

/-! ## Optional addresses and contexts -/

theorem optNames_eq : Names.«Options::Option<&[Field; 32]>» = optAddrEnum := by decide +kernel

/-- **`Aggregation::aggr_opt_address_eq`** is the mirror's `optAddrEq`; no allocation. -/
theorem opt_address_eq_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {o p : OptAddr} (hx : RepOptAddr h o x) (hy : RepOptAddr h p y)
    (ob : ObsFn W "Aggregation::aggr_opt_address_eq" [x, y] h r h' cs) :
    r = natV (optAddrEq o p) ∧ h' = h := by
  rcases «Aggregation::aggr_opt_address_eq».obs ob with
    ⟨ex, ey, rfl, rfl, -⟩ | ⟨w, ex, -, ey, rfl, rfl, -⟩ | ⟨w, -, ex, ey, rfl, rfl, -⟩ |
    ⟨vx, vy, cs', -, ex, -, ey, ev, -⟩
  · subst ex ey
    cases o with
    | none =>
      cases p with
      | none => simp [optAddrEq]
      | some e => obtain ⟨_, he, _⟩ := hy; simp at he
    | some d => obtain ⟨_, he, _⟩ := hx; simp at he
  · subst ex ey
    cases o with
    | none =>
      cases p with
      | none => simp [RepOptAddr] at hy
      | some e => simp [optAddrEq]
    | some d => obtain ⟨_, he, _⟩ := hx; simp at he
  · subst ex ey
    cases o with
    | none => simp [RepOptAddr] at hx
    | some d =>
      cases p with
      | none => simp [optAddrEq]
      | some e => obtain ⟨_, he, _⟩ := hy; simp at he
  · subst ex ey
    cases o with
    | none => simp [RepOptAddr] at hx
    | some d =>
      cases p with
      | none => simp [RepOptAddr] at hy
      | some e =>
        obtain ⟨px, hex, hpx⟩ := hx
        obtain ⟨py, hey, hpy⟩ := hy
        rw [← optNames_eq] at hex hey
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hex hey
        subst hex hey
        exact address_eq_refines hpx hpy ev

/-- **`Aggregation::aggr_assert_same_context_base`**: the contexts agree in specification,
binding and validator (`aggrAssertSameContextBase = 1`); no allocation. -/
theorem assert_same_context_base_refines {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {c d : CheckEnvCtx} (hx : RepCtx h c x) (hy : RepCtx h d y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_context_base" [x, y] h r h' cs) :
    aggrAssertSameContextBase c d = 1 ∧ h' = h := by
  obtain ⟨sa, ba, oa, va, sb, bb, ob', vb, v1, m1, cs1, v2, m2, cs2, ex, ey, ev1, e1, ev2, e2, ev,
    -, rfl, -⟩ := «Aggregation::aggr_assert_same_context_base».obs ob
  obtain ⟨s, b, o, rfl, hs, hb, -, hcv⟩ := hx
  obtain ⟨s', b', o', rfl, hs', hb', -, hdv⟩ := hy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ex ey
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ex
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ey
  obtain ⟨r1, rfl⟩ := address_eq_refines hs hs' ev1
  obtain ⟨r2, rfl⟩ := address_eq_refines (hb.mono (Heap.Extends.refl _))
    (hb'.mono (Heap.Extends.refl _)) ev2
  subst r1 r2
  have q1 := eq_one_of_natV (digestBytesEq_01 _ _) e1
  have q2 := eq_one_of_natV (digestBytesEq_01 _ _) e2
  have q3 : c.validator = d.validator := natV_inj hcv hdv ev
  refine ⟨?_, rfl⟩
  simp [aggrAssertSameContextBase, q1, q2, q3]

end Refine.Aggregation
