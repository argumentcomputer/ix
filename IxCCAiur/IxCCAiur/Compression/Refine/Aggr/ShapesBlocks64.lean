import IxCCAiur.Compression.Refine.Aggr.ShapesParse
import IxCCAiur.Compression.Refine.Aggr.ShapesMeta

/-! Exact block calls and stream lengths for the full-width address reader. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 CheckEnvCtx64 RepCtx64
  readAddr64 readOptAddr64 parseCheckEnv64 readAddr64_ofBytes b2m16Addr b2m16KeyDigest
  pack_hash_b2m16_spec)

/-- The comparator sees the entire 64-byte heap cell. -/
theorem address_eq64_refines {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {a b : Addr64} (hx : RepAddr64 h a x) (hy : RepAddr64 h b y)
    (ob : ObsFn W "B2M16::address64_eq" [x, y] h r h' cs) :
    r = natV (if a = b then 1 else 0) ∧ h' = h := by
  rw [natV_ite]
  exact Refine.Aggr.B2M16.address64_eq_refines hx hy ob

theorem optNames64_eq :
    Names.«Options::Option<&[Field; 64]>» = Refine.Aggr.B2M16.optAddr64Enum :=
  Refine.Aggr.B2M16.optAddr64Enum_eq

theorem opt_address_eq64_refines {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {o p : Option Addr64} (hx : RepOptAddr64 h o x) (hy : RepOptAddr64 h p y)
    (ob : ObsFn W "Aggregation::aggr_opt_address_eq" [x, y] h r h' cs) :
    r = natV (if o = p then 1 else 0) ∧ h' = h := by
  rw [natV_ite]
  exact Refine.Aggr.B2M16.opt_address64_eq_refines hx hy ob

/-- A successful base comparison identifies both addresses and the validator.
The program checks the optional axioms separately. -/
theorem assert_same_context_base64_refines {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {c d : CheckEnvCtx64} (hx : RepCtx64 h c x) (hy : RepCtx64 h d y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_context_base" [x, y] h r h' cs) :
    (c.spec = d.spec ∧ c.binding = d.binding ∧ c.validator = d.validator) ∧ h' = h := by
  simpa [Refine.Aggr.B2M16.assertSameContextBase64] using
    Refine.Aggr.B2M16.assert_same_context_base64_refines hx hy ob

/-- Each block reader runs without nested calls. -/
private theorem read32_calls {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_read_32" [s] h r h' cs) : cs = [] := by
  cases «Aggregation::aggr_read_32».obs ob
  assumption

/-- The full reader records both block calls in order. -/
theorem read_address64_calls {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs) :
    cs.map (·.name) = ["Aggregation::aggr_read_32", "Aggregation::aggr_read_32"] := by
  cases «Aggregation::aggr_read_address».obs ob
  repeat consume_obs "Aggregation::aggr_read_32" with obtain rfl := read32_calls hcur
  subst cs
  rfl

theorem read_address64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs) :
    Heap.Extends h h' ∧
    cs.map (·.name) = ["Aggregation::aggr_read_32", "Aggregation::aggr_read_32"] ∧
    ∃ (a : Addr64) (l' : List UInt8) (addr rest : SourceValue F),
      readAddr64 (ofBytes l) = some (a, ofBytes l') ∧
      r = .tuple [addr, rest] ∧ RepAddr64 h' a addr ∧ Stream h' l' rest ∧
      l'.length + 64 = l.length := by
  obtain ⟨ext, h64, x, y, hr, hx, hy⟩ := Refine.Aggr.B2M16.read_address64_refines hs ob
  exact ⟨ext, read_address64_calls ob, _, _, x, y, readAddr64_ofBytes l h64, hr, hx, hy,
    by simp; omega⟩

/-- **`Aggregation::aggr_get_opt_address`** on a stream is the mirror's `readOptAddr64`. -/
theorem get_opt_address64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_get_opt_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ (o : Option Addr64) (l' : List UInt8) (ov rest : SourceValue F),
      readOptAddr64 (ofBytes l) = some (o, ofBytes l') ∧
      r = .tuple [ov, rest] ∧ RepOptAddr64 h' o ov ∧ Stream h' l' rest ∧
      l'.length + (if o.isSome then 65 else 1) = l.length := by
  rcases «Aggregation::aggr_get_opt_address».obs ob with
    ⟨m1, cs1, tag, rest, m2, cs2, rb, tf, rfl, rfl, -⟩ |
    ⟨m1, cs1, tag, rest, m2, cs2, m3, cs3, addr, stop, rb, tf, ra, rfl, rfl, -⟩
  · obtain ⟨rfl, -, b, l', rest', rfl, hv, hl'⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨he, rfl, -⟩ := to_field_refines tf
    have hb : b.toNat = 0 := byte_of_to_field (by decide) he (by simp)
    refine ⟨Heap.Extends.refl _, .none, l', _, _, ?_, rfl, by rw [optNames64_eq]; rfl, hl',
      by simp⟩
    simp [readOptAddr64, readU8_ofBytes_cons, hb]
  · obtain ⟨rfl, -, b, l', rest', rfl, hv, hl'⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨he, rfl, -⟩ := to_field_refines tf
    have hb : b.toNat = 1 := byte_of_to_field (by decide) he (by simp)
    obtain ⟨e3, -, a, l'', addr', rest'', hrd, hv3, hra, hs'', hlen⟩ := read_address64_refines hl' ra
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
    obtain ⟨rfl, rfl⟩ := hv3
    refine ⟨e3, .some a, l'', _, _, ?_, rfl, ⟨_, by rw [optNames64_eq], hra⟩, hs'',
      by simp; omega⟩
    simp [readOptAddr64, readU8_ofBytes_cons, hb, hrd]

/-- Complete consumption of the check-environment payload, with the parsed
context, root and optional assumptions all represented in the returned heap. -/
theorem parse_check_env64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check_env" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseCheckEnv64 (ofBytes l)).ok = 1 ∧ ∃ cv rv av : SourceValue F,
      r = .tuple [cv, rv, av] ∧ RepCtx64 h' (parseCheckEnv64 (ofBytes l)).ctx cv ∧
      RepAddr64 h' (parseCheckEnv64 (ofBytes l)).root rv ∧
      RepOptAddr64 h' (parseCheckEnv64 (ofBytes l)).assumptions av :=
  Refine.Aggr.B2M16.parse_check_env64_refines hs ob

end Refine.Aggregation
