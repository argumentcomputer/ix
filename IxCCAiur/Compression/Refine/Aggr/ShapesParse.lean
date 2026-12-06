import IxCCAiur.Compression.Refine.Aggr.ShapesUnion
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # Claim parsers of `Aggregation` (`Refine.Aggregation`)

The byte-level readers the pair shapes apply to claim preimages, against the mirror:

* `read_address_refines`: `Aggregation::aggr_read_address` takes 32 bytes of a stream and stores
  them as an address; the mirror's `readDigest` reads the same address;
* `get_opt_address_refines`: `Aggregation::aggr_get_opt_address` is `readOptAddr`;
* `parse_check_env_refines`: `Aggregation::aggr_parse_check_env` on the bytes of a stream that it
  consumes completely is `aggrParseCheckEnv`, which accepts. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Sample (stream_cons_inv stream_nil_inv stream_mono)
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open WireBridge (ofBytes)

/-- A byte whose field value is a literal below `256` is that literal. -/
theorem byte_eq_of_cast {b : UInt8} {k : Nat} (hk : k < 256) (e : ((b.toNat : Nat) : F) = (k : F)) :
    b.toNat = k :=
  natCast_inj (lt_of_lt_of_le b.toNat_lt (by decide)) (lt_of_lt_of_le hk (by decide)) e

/-- **`Aggregation::aggr_read_address`** on a stream: the first 32 bytes form an address `a`, which
the result points to in a one-cell extension of the heap; `readDigest` reads `addrDB a` and the
same rest. -/
theorem read_address_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ cs = [] ∧ ∃ (a : Address) (l' : List UInt8) (addr rest : SourceValue F),
      readDigest (ofBytes l) = { ok := 1, val := addrDB a, rest := ofBytes l' } ∧
      r = .tuple [addr, rest] ∧ RepAddr h' (addrDB a) addr ∧ Stream h' l' rest ∧
      l'.length + 32 = l.length := by
  obtain ⟨b0, s0, b1, s1, b2, s2, b3, s3, b4, s4, b5, s5, b6, s6, b7, s7, b8, s8, b9, s9, b10, s10, b11, s11, b12, s12, b13, s13, b14, s14, b15, s15, b16, s16, b17, s17, b18, s18, b19, s19, b20, s20, b21, s21, b22, s22, b23, s23, b24, s24, b25, s25, b26, s26, b27, s27, b28, s28, b29, s29, b30, s30, b31, s31, m, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, hr, hm, rfl, rfl⟩ := «Aggregation::aggr_read_address».obs ob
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
  subst hm hr
  refine ⟨Heap.Extends.snoc _ _, rfl, addrOf x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31, t31, _, _,
    readDigest_ofBytes x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 t31, rfl, ⟨_, rfl, h.length, _, ?_, List.getElem?_concat_length, ?_⟩,
    stream_mono (Heap.Extends.snoc _ _) q31, by simp⟩
  · simp [addrTy, Value.type, IxVM.Refinement.Ingress.bv]
  · simp [Aiur.Library.Bytes.RepAddress, addrOf, IxVM.Refinement.Ingress.bv]


theorem byte_of_to_field {b : UInt8} {k : Nat} (hk : k < 256) {v : SourceValue F}
    (hv : v = byteV b) (e : v = .field (k : F)) : b.toNat = k := by
  subst hv
  exact byte_eq_of_cast hk (Value.field.inj e)

/-- **`Aggregation::aggr_get_opt_address`** on a stream is the mirror's `readOptAddr`. -/
theorem get_opt_address_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_get_opt_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ (o : OptAddr) (l' : List UInt8) (ov rest : SourceValue F),
      readOptAddr (ofBytes l) = { ok := 1, val := o, rest := ofBytes l' } ∧
      r = .tuple [ov, rest] ∧ RepOptAddr h' o ov ∧ Stream h' l' rest ∧ l'.length < l.length := by
  rcases «Aggregation::aggr_get_opt_address».obs ob with
    ⟨m1, cs1, tag, rest, m2, cs2, rb, tf, rfl, rfl, -⟩ |
    ⟨m1, cs1, tag, rest, m2, cs2, m3, cs3, addr, stop, rb, tf, ra, rfl, rfl, -⟩
  · obtain ⟨rfl, -, b, l', rest', rfl, hv, hl'⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨he, rfl, -⟩ := to_field_refines tf
    have hb : b.toNat = 0 := byte_of_to_field (by decide) he (by simp)
    refine ⟨Heap.Extends.refl _, .none, l', _, _, ?_, rfl, by rw [optNames_eq]; rfl, hl',
      by simp⟩
    simp [readOptAddr, readU8_ofBytes_cons, hb]
  · obtain ⟨rfl, -, b, l', rest', rfl, hv, hl'⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨he, rfl, -⟩ := to_field_refines tf
    have hb : b.toNat = 1 := byte_of_to_field (by decide) he (by simp)
    obtain ⟨e3, -, a, l'', addr', rest'', hrd, hv3, hra, hs'', hlen⟩ := read_address_refines hl' ra
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
    obtain ⟨rfl, rfl⟩ := hv3
    refine ⟨e3, .some (addrDB a), l'', _, _, ?_, rfl, ⟨_, by rw [optNames_eq], hra⟩, hs'',
      by simp; omega⟩
    simp [readOptAddr, readU8_ofBytes_cons, hb, hrd]

theorem validator_cases {b : UInt8}
    (e : ((b.toNat : F) - 3) * ((b.toNat : F) - 4) * ((b.toNat : F) - 5) = 0) :
    b.toNat = 3 ∨ b.toNat = 4 ∨ b.toNat = 5 := by
  rcases mul_eq_zero.1 e with e | e
  · rcases mul_eq_zero.1 e with e | e
    · exact Or.inl (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e))
    · exact Or.inr (Or.inl (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e)))
  · exact Or.inr (Or.inr (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e)))

/-- **`Aggregation::aggr_parse_check_env`** on a stream it consumes completely: the mirror's
`aggrParseCheckEnv` accepts the bytes, and the result represents its context, root and
assumptions. -/
theorem parse_check_env_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check_env" [s] h r h' cs) :
    Heap.Extends h h' ∧ (aggrParseCheckEnv (ofBytes l)).ok = 1 ∧ ∃ cv rv av : SourceValue F,
      r = .tuple [cv, rv, av] ∧ RepCtx h' (aggrParseCheckEnv (ofBytes l)).ctx cv ∧
      RepAddr h' (aggrParseCheckEnv (ofBytes l)).root rv ∧
      RepOptAddr h' (aggrParseCheckEnv (ofBytes l)).assumptions av := by
  obtain ⟨m1, cs1, tag, s1, v1, m2, cs2, m3, cs3, fmt, s2, v2, m4, cs4, m5, cs5, vb, s3, v3, m6,
    cs6, vprod, p12, y5, x3, y4, m7, cs7, spec, s4, m8, cs8, bnd, s5, m9, cs9, ax, s6, m10, cs10,
    root, s7, m11, cs11, asm, stop, rb1, tf1, e1, rb2, tf2, e2, rb3, tf3, o1, o2, o3, o4, o5, ez,
    ra1, ra2, go1, ra3, go2, ld, rfl, rfl, -⟩ := «Aggregation::aggr_parse_check_env».obs ob
  obtain ⟨rfl, -, b1, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1
  have hb1 : b1.toNat = 229 := byte_of_to_field (by decide) rfl (by rw [e1]; simp)
  obtain ⟨rfl, -, b2, l2, r2, rfl, hv, hl2⟩ := read_byte_refines hl1 rb2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf2
  have hb2 : b2.toNat = 4 := byte_of_to_field (by decide) rfl (by rw [e2]; simp)
  obtain ⟨rfl, -, b3, l3, r3, rfl, hv, hl3⟩ := read_byte_refines hl2 rb3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf3
  simp only [evalBinOp, Except.ok.injEq] at o1 o2 o4
  subst o1 o2 o4
  simp only [evalBinOp, Except.ok.injEq] at o3
  subst o3
  simp only [evalBinOp, Except.ok.injEq] at o5
  subst o5
  have hv3 := validator_cases (Value.field.inj ez)
  obtain ⟨eA, -, a1, l4, spec', s4', hrd1, hv, hrep1, hs4, -⟩ := read_address_refines hl3 ra1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨eB, -, a2, l5, bnd', s5', hrd2, hv, hrep2, hs5, -⟩ := read_address_refines hs4 ra2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨eC, o, l6, ax', s6', hro1, hv, hrep3, hs6, -⟩ := get_opt_address_refines hs5 go1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨eD, -, a3, l7, root', s7', hrd3, hv, hrep4, hs7, -⟩ := read_address_refines hs6 ra3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨eE, o', l8, asm', s8', hro2, hv, hrep5, hs8, -⟩ := get_opt_address_refines hs7 go2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := stream_nil_inv hs8 ld
  have key : aggrParseCheckEnv (ofBytes (b1 :: b2 :: b3 :: l3)) =
      ⟨1, ⟨addrDB a1, addrDB a2, o, b3.toNat⟩, addrDB a3, o'⟩ := by
    have e0 : ofBytes ([] : List UInt8) = .nil := rfl
    rcases hv3 with h3 | h3 | h3 <;>
      simp [aggrParseCheckEnv, readU8_ofBytes_cons, hb1, hb2, h3, hrd1, hrd2, hro1, hrd3, hro2, e0]
  rw [key]
  refine ⟨eA.trans (eB.trans (eC.trans (eD.trans eE))), rfl, _, _, _, rfl,
    ⟨_, _, _, rfl, hrep1.mono (eB.trans (eC.trans (eD.trans eE))),
      hrep2.mono (eC.trans (eD.trans eE)), hrep3.mono (eD.trans eE),
      lt_of_lt_of_le b3.toNat_lt (by decide)⟩, hrep4.mono eE, hrep5⟩

end Refine.Aggregation
