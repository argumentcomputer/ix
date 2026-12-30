import IxCCAiur.Compression.Refine.Aggr.ShapesRead
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # 64-byte `B2M16` claim parsers of `Aggregation` (`Refine.Aggregation`)

The byte-level readers the pair shapes apply to claim preimages, against the 64-byte `B2M16`
parsers (`Refine.Aggr.B2M16`):

* `read_address_refines`: `Aggregation::aggr_read_address` takes 64 bytes of a stream and stores
  them as a `B2M16::Address64Ref` (`readAddr64`, `RepAddr64`);
* `get_opt_address_refines`: `Aggregation::aggr_get_opt_address` is `readOptAddr64`
  (`RepOptAddr64`);
* `parse_check_env_refines`: `Aggregation::aggr_parse_check_env` on the bytes of a stream that
  it consumes completely is `parseCheckEnv64`, which accepts (`RepCtx64`, `RepAddr64`,
  `RepOptAddr64`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 RepCtx64 addr64OfList readAddr64
  readAddr64_ofBytes readOptAddr64 parseCheckEnv64 read_address64_refines
  get_opt_address64_refines parse_check_env64_refines)
open WireBridge (ofBytes)

/-- A byte whose field value is a literal below `256` is that literal. -/
theorem byte_eq_of_cast {b : UInt8} {k : Nat} (hk : k < 256) (e : ((b.toNat : Nat) : F) = (k : F)) :
    b.toNat = k :=
  natCast_inj (lt_of_lt_of_le b.toNat_lt (by decide)) (lt_of_lt_of_le hk (by decide)) e

/-- **`Aggregation::aggr_read_address`** on a stream: the first 64 bytes form a `B2M16` address
`a`, which the result points to in a one-cell extension of the heap; `readAddr64` reads `a` and
the same rest. -/
theorem read_address_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ (a : Addr64) (l' : List UInt8) (addr rest : SourceValue F),
      readAddr64 (ofBytes l) = some (a, ofBytes l') ∧
      r = .tuple [addr, rest] ∧ RepAddr64 h' a addr ∧ Stream h' l' rest ∧
      l'.length + 64 = l.length := by
  obtain ⟨ext, h64, av, rest, hr, hrep, hst⟩ := read_address64_refines hs ob
  exact ⟨ext, addr64OfList (l.take 64), l.drop 64, av, rest,
    readAddr64_ofBytes l h64, hr, hrep, hst, by simp; omega⟩

theorem byte_of_to_field {b : UInt8} {k : Nat} (hk : k < 256) {v : SourceValue F}
    (hv : v = byteV b) (e : v = .field (k : F)) : b.toNat = k := by
  subst hv
  exact byte_eq_of_cast hk (Value.field.inj e)

private theorem readAddr64_go_len : ∀ (n : Nat) (bs : ByteList) (acc : List UInt8)
    (out : List UInt8) (rest : ByteList),
    readAddr64.go n bs acc = some (out, rest) → byteListLen rest + n = byteListLen bs
  | 0, bs, acc, out, rest, h => by
    simp only [readAddr64.go, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    simp
  | n + 1, .nil, acc, out, rest, h => by simp [readAddr64.go] at h
  | n + 1, .cons b s, acc, out, rest, h => by
    simp only [readAddr64.go] at h
    split at h
    · have ih := readAddr64_go_len n s (UInt8.ofNat b :: acc) out rest h
      simp only [byteListLen]
      omega
    · cases h

private theorem readOptAddr64_length_lt {l l' : List UInt8} {o : Option Addr64}
    (h : readOptAddr64 (ofBytes l) = some (o, ofBytes l')) : l'.length < l.length := by
  cases l with
  | nil => simp [readOptAddr64, ofBytes, readU8] at h
  | cons b tl =>
    simp only [readOptAddr64, readU8_ofBytes_cons] at h
    by_cases h0 : b.toNat = 0
    · simp only [h0, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hlen := congrArg byteListLen h.2
      simp only [WireBridge.byteListLen_ofBytes] at hlen
      rw [← hlen]
      simp
    · by_cases h1 : b.toNat = 1
      · simp only [h1, show (1 == 0) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at h
        unfold readAddr64 at h
        cases hgo : readAddr64.go 64 (ofBytes tl) [] with
        | none => simp [hgo] at h
        | some p =>
          rcases p with ⟨bs, rest⟩
          simp only [hgo, Option.some.injEq, Prod.mk.injEq] at h
          have hlen := readAddr64_go_len 64 (ofBytes tl) [] bs rest hgo
          rw [h.2, WireBridge.byteListLen_ofBytes, WireBridge.byteListLen_ofBytes] at hlen
          simp only [List.length_cons]
          omega
      · simp [h0, h1] at h

/-- **`Aggregation::aggr_get_opt_address`** on a stream is `readOptAddr64` (`RepOptAddr64`). -/
theorem get_opt_address_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_get_opt_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ (o : Option Addr64) (l' : List UInt8) (ov rest : SourceValue F),
      readOptAddr64 (ofBytes l) = some (o, ofBytes l') ∧
      r = .tuple [ov, rest] ∧ RepOptAddr64 h' o ov ∧ Stream h' l' rest ∧ l'.length < l.length := by
  obtain ⟨ext, o, l', ov, rest, hro, hr, hrep, hst⟩ := get_opt_address64_refines hs ob
  exact ⟨ext, o, l', ov, rest, hro, hr, hrep, hst, readOptAddr64_length_lt hro⟩

theorem validator_cases {b : UInt8}
    (e : ((b.toNat : F) - 3) * ((b.toNat : F) - 4) * ((b.toNat : F) - 5) = 0) :
    b.toNat = 3 ∨ b.toNat = 4 ∨ b.toNat = 5 := by
  rcases mul_eq_zero.1 e with e | e
  · rcases mul_eq_zero.1 e with e | e
    · exact Or.inl (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e))
    · exact Or.inr (Or.inl (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e)))
  · exact Or.inr (Or.inr (byte_eq_of_cast (by decide) (by exact_mod_cast sub_eq_zero.1 e)))

/-- **`Aggregation::aggr_parse_check_env`** on a stream it consumes completely: `parseCheckEnv64`
accepts the bytes, and the result represents its 64-byte context, root and assumptions. -/
theorem parse_check_env_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check_env" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseCheckEnv64 (ofBytes l)).ok = 1 ∧ ∃ cv rv av : SourceValue F,
      r = .tuple [cv, rv, av] ∧ RepCtx64 h' (parseCheckEnv64 (ofBytes l)).ctx cv ∧
      RepAddr64 h' (parseCheckEnv64 (ofBytes l)).root rv ∧
      RepOptAddr64 h' (parseCheckEnv64 (ofBytes l)).assumptions av :=
  parse_check_env64_refines hs ob

/-- info: 'Refine.Aggregation.read_address_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_address_refines

/-- info: 'Refine.Aggregation.get_opt_address_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms get_opt_address_refines

/-- info: 'Refine.Aggregation.parse_check_env_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parse_check_env_refines

end Refine.Aggregation
