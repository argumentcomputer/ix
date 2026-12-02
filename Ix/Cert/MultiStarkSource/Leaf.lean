import Ix.Cert.MultiStarkSource.Mirrors.LibBase
import Ix.IxVM.Refinement.Deserialize

/-! # The aggregator's byte readers at source level

The proof bytes reach the aggregator as hints: `ProofDeserialize::read_u8_at(i)` reads one
field element from the channel-0 hint `stark.io.read1` at index `i`, and
`ProofDeserialize::read_u64_at(i)` eight from `stark.io.read8`. Nothing about the hinted
values is assumed: each is checked a byte by the `UInt8` lookups (`UInt8::from_field`, the
map of the byte tables, and `UInt8::from_fields`, which looks the pair up in
`UInt8::range_pair`). What a derivation fixes is therefore the shape of the result:

* `u8_fromField`, `u8_fromFields`: the byte checks return their inputs, which are bytes;
* `read_u8_at_spec`: `read_u8_at(i)` returns some byte and the next index `i + 1`;
* `read_u64_at_spec`: `read_u64_at(i)` returns some eight bytes and the next index `i + 8`.

Every derivation leaves the heap as it found it. The static tables of
`MultiStarkSource.Aggregate.source` are IxVM's, so the lookups are inverted by IxVM's lemmas
about them (`IxVM.Refinement.Deserialize.fromField_mapCall_inv`, `rangePair_mapCall_inv`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace MultiStarkSource.Aggregate.Leaf

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Mirrors (W)
open IxVM.Refinement.Deserialize (fromField_mapCall_inv rangePair_mapCall_inv)

/-- A checked byte (`UInt8::U8`) as a value: its value as a field element. -/
abbrev byteV (b : UInt8) : SourceValue F := .field (b.toNat : F)

theorem byteV_ofNat {x : Nat} (hx : x < 256) : byteV (UInt8.ofNat x) = .field (x : F) := by
  simp [byteV, Nat.mod_eq_of_lt hx]

/-- `UInt8::from_field` is a map of the byte tables, not a function. -/
theorem fromField_none :
    MultiStarkSource.Aggregate.source.program.sourceFunction? "UInt8::from_field" = none :=
  Program.sourceFunction?_of_key
    (MultiStarkSource.Aggregate.mapKeys_fresh _
      (List.getElem_mem (l := MultiStarkSource.Aggregate.maps) (n := 0) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

/-- **`UInt8::from_field` checks a byte**: it returns its input, which is a byte. -/
theorem u8_fromField {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_field" [x] h r h') :
    ∃ b : UInt8, x = byteV b ∧ r = byteV b ∧ h' = h := by
  have hm := ev.map_row fromField_none
  obtain ⟨rfl, rfl, n, hn, rfl⟩ := fromField_mapCall_inv hm
  exact ⟨UInt8.ofNat n, (byteV_ofNat hn).symm, (byteV_ofNat hn).symm, rfl⟩

/-- **`UInt8::from_fields` checks two bytes**: its result is its inputs, which are bytes. -/
theorem u8_fromFields {x y r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_fields" [x, y] h r h') :
    ∃ a b : UInt8, x = byteV a ∧ y = byteV b ∧ r = .tuple [byteV a, byteV b] ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt8::from_fields».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  simp only [Mirrors.«UInt8::from_fields», bind, Option.bind] at run
  cases hm : mapCall MultiStarkSource.Aggregate.source.tables "UInt8::range_pair" [x, y] h with
  | none => simp [hm] at run
  | some wh =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at run
    rcases wh with ⟨w, h1⟩
    obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := rangePair_mapCall_inv hm
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨UInt8.ofNat a, UInt8.ofNat b, (byteV_ofNat ha).symm, (byteV_ofNat hb).symm,
      by rw [byteV_ofNat ha, byteV_ofNat hb], rfl⟩

theorem add_field (a b : F) :
    evalBinOp .add (.field a : SourceValue F) (.field b) = .ok (.field (a + b)) := rfl

/-- **`ProofDeserialize::read_u8_at(i)`** returns a byte and the next index, and leaves the
heap. -/
theorem read_u8_at_spec {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_u8_at" [.field i] h r h') :
    ∃ b : UInt8, r = .tuple [byteV b, .field (i + 1)] ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.ProofDeserialize.read_u8_at.lookup
    (by simp [MultiStarkSource.Aggregate.ProofDeserialize.read_u8_at, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.ProofDeserialize.read_u8_at] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨inp, c, dk, -, rfl⟩ := d3.hint_inv
  obtain ⟨vs6, args7, rfl⟩ := dk.tuple_inv
  obtain ⟨v8, vs9, m10, rfl, d11, args12⟩ := args7.cons_inv
  obtain ⟨rfl, rfl⟩ := d11.literal_inv
  obtain ⟨v13, vs14, m15, rfl, d16, args17⟩ := args12.cons_inv
  obtain ⟨-, rfl⟩ := d16.var_inv
  obtain ⟨rfl, rfl⟩ := args17.nil_inv
  obtain ⟨ys18, -, hl19, ml20⟩ := matchPattern_array_inv mt4
  rcases ys18 with _ | ⟨y21, _ | ⟨_, _⟩⟩ <;> simp at hl19
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml20
  subst ml20
  obtain ⟨vs22, args23, rfl⟩ := d5.tuple_inv
  obtain ⟨v24, vs25, m26, rfl, d27, args28⟩ := args23.cons_inv
  obtain ⟨vs29, m30, args31, callee32⟩ := d27.call_inv
  obtain ⟨v33, vs34, m35, rfl, d36, args37⟩ := args31.cons_inv
  obtain ⟨l38, rfl⟩ := d36.var_inv
  simp at l38
  subst l38
  obtain ⟨rfl, rfl⟩ := args37.nil_inv
  rw [instanceName_plain_some] at callee32
  obtain ⟨b, rfl, rfl, rfl⟩ := u8_fromField callee32
  obtain ⟨v39, vs40, m41, rfl, d42, args43⟩ := args28.cons_inv
  obtain ⟨x44, y45, m46, d47, d48, op49⟩ := d42.binary_inv
  obtain ⟨l50, rfl⟩ := d47.var_inv
  simp at l50
  subst l50
  obtain ⟨rfl, rfl⟩ := d48.literal_inv
  obtain ⟨rfl, rfl⟩ := args43.nil_inv
  rw [add_field] at op49
  cases op49
  exact ⟨b, rfl, rfl⟩

/-- **`ProofDeserialize::read_u64_at(i)`** returns eight bytes (a `UInt64::U64`, little
endian) and the next index, and leaves the heap. -/
theorem read_u64_at_spec {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_u64_at" [.field i] h r h') :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
      r = .tuple [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5,
        byteV b6, byteV b7], .field (i + 8)] ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.ProofDeserialize.read_u64_at.lookup
    (by simp [MultiStarkSource.Aggregate.ProofDeserialize.read_u64_at, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.ProofDeserialize.read_u64_at] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨inp, c, dk, -, rfl⟩ := d3.hint_inv
  obtain ⟨vs6, args7, rfl⟩ := dk.tuple_inv
  obtain ⟨v8, vs9, m10, rfl, d11, args12⟩ := args7.cons_inv
  obtain ⟨rfl, rfl⟩ := d11.literal_inv
  obtain ⟨v13, vs14, m15, rfl, d16, args17⟩ := args12.cons_inv
  obtain ⟨-, rfl⟩ := d16.var_inv
  obtain ⟨rfl, rfl⟩ := args17.nil_inv
  obtain ⟨ys18, -, hl19, ml20⟩ := matchPattern_array_inv mt4
  rcases ys18 with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ |
    ⟨y7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl19
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml20
  subst ml20
  -- four byte-pair checks, each bound by a tuple pattern
  obtain ⟨p0, n0, bs0, dx0, mt0, d0⟩ := d5.letValue_inv
  obtain ⟨vsa0, ma0, argsa0, callee0⟩ := dx0.call_inv
  obtain ⟨_, _, _, rfl, da0, argsb0⟩ := argsa0.cons_inv
  obtain ⟨la0, rfl⟩ := da0.var_inv
  simp at la0
  subst la0
  obtain ⟨_, _, _, rfl, db0, argsc0⟩ := argsb0.cons_inv
  obtain ⟨lb0, rfl⟩ := db0.var_inv
  simp at lb0
  subst lb0
  obtain ⟨rfl, rfl⟩ := argsc0.nil_inv
  rw [instanceName_plain_some] at callee0
  obtain ⟨b0, b1, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee0
  obtain ⟨zs0, hp0, hl0, ml0⟩ := matchPattern_tuple_inv mt0
  rcases zs0 with _ | ⟨z0, _ | ⟨z1, _ | ⟨_, _⟩⟩⟩ <;> simp at hl0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp0
  rcases hp0 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml0
  subst ml0
  obtain ⟨p1, n1, bs1, dx1, mt1, d1⟩ := d0.letValue_inv
  obtain ⟨vsa1, ma1, argsa1, callee1⟩ := dx1.call_inv
  obtain ⟨_, _, _, rfl, da1, argsb1⟩ := argsa1.cons_inv
  obtain ⟨la1, rfl⟩ := da1.var_inv
  simp at la1
  subst la1
  obtain ⟨_, _, _, rfl, db1, argsc1⟩ := argsb1.cons_inv
  obtain ⟨lb1, rfl⟩ := db1.var_inv
  simp at lb1
  subst lb1
  obtain ⟨rfl, rfl⟩ := argsc1.nil_inv
  rw [instanceName_plain_some] at callee1
  obtain ⟨b2, b3, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee1
  obtain ⟨zs1, hp1, hl1, ml1⟩ := matchPattern_tuple_inv mt1
  rcases zs1 with _ | ⟨z2, _ | ⟨z3, _ | ⟨_, _⟩⟩⟩ <;> simp at hl1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp1
  rcases hp1 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml1
  subst ml1
  obtain ⟨p2, n2, bs2', dx2, mt2, d2⟩ := d1.letValue_inv
  obtain ⟨vsa2, ma2, argsa2, callee2⟩ := dx2.call_inv
  obtain ⟨_, _, _, rfl, da2, argsb2⟩ := argsa2.cons_inv
  obtain ⟨la2, rfl⟩ := da2.var_inv
  simp at la2
  subst la2
  obtain ⟨_, _, _, rfl, db2, argsc2⟩ := argsb2.cons_inv
  obtain ⟨lb2, rfl⟩ := db2.var_inv
  simp at lb2
  subst lb2
  obtain ⟨rfl, rfl⟩ := argsc2.nil_inv
  rw [instanceName_plain_some] at callee2
  obtain ⟨b4, b5, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee2
  obtain ⟨zs2, hp2, hl2, ml2⟩ := matchPattern_tuple_inv mt2
  rcases zs2 with _ | ⟨z4, _ | ⟨z5, _ | ⟨_, _⟩⟩⟩ <;> simp at hl2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp2
  rcases hp2 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
  subst ml2
  obtain ⟨p3, n3, bs3, dx3, mt3, d3'⟩ := d2.letValue_inv
  obtain ⟨vsa3, ma3, argsa3, callee3⟩ := dx3.call_inv
  obtain ⟨_, _, _, rfl, da3, argsb3⟩ := argsa3.cons_inv
  obtain ⟨la3, rfl⟩ := da3.var_inv
  simp at la3
  subst la3
  obtain ⟨_, _, _, rfl, db3, argsc3⟩ := argsb3.cons_inv
  obtain ⟨lb3, rfl⟩ := db3.var_inv
  simp at lb3
  subst lb3
  obtain ⟨rfl, rfl⟩ := argsc3.nil_inv
  rw [instanceName_plain_some] at callee3
  obtain ⟨b6, b7, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee3
  obtain ⟨zs3, hp3, hl3, ml3⟩ := matchPattern_tuple_inv mt3
  rcases zs3 with _ | ⟨z6, _ | ⟨z7, _ | ⟨_, _⟩⟩⟩ <;> simp at hl3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp3
  rcases hp3 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml3
  subst ml3
  -- the result: the eight bytes and the next index
  obtain ⟨vs, args, rfl⟩ := d3'.tuple_inv
  obtain ⟨_, _, _, rfl, darr, args'⟩ := args.cons_inv
  obtain ⟨ws, wargs, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, rfl, e0, w0⟩ := wargs.cons_inv
  obtain ⟨q0, rfl⟩ := e0.var_inv
  obtain ⟨_, _, _, rfl, e1, w1⟩ := w0.cons_inv
  obtain ⟨q1, rfl⟩ := e1.var_inv
  obtain ⟨_, _, _, rfl, e2, w2⟩ := w1.cons_inv
  obtain ⟨q2, rfl⟩ := e2.var_inv
  obtain ⟨_, _, _, rfl, e3, w3⟩ := w2.cons_inv
  obtain ⟨q3, rfl⟩ := e3.var_inv
  obtain ⟨_, _, _, rfl, e4, w4⟩ := w3.cons_inv
  obtain ⟨q4, rfl⟩ := e4.var_inv
  obtain ⟨_, _, _, rfl, e5, w5⟩ := w4.cons_inv
  obtain ⟨q5, rfl⟩ := e5.var_inv
  obtain ⟨_, _, _, rfl, e6, w6⟩ := w5.cons_inv
  obtain ⟨q6, rfl⟩ := e6.var_inv
  obtain ⟨_, _, _, rfl, e7, w7⟩ := w6.cons_inv
  obtain ⟨q7, rfl⟩ := e7.var_inv
  obtain ⟨rfl, rfl⟩ := w7.nil_inv
  simp at q0 q1 q2 q3 q4 q5 q6 q7
  subst q0 q1 q2 q3 q4 q5 q6 q7
  obtain ⟨_, _, _, rfl, dadd, args''⟩ := args'.cons_inv
  obtain ⟨x, y, m, dx, dy, op⟩ := dadd.binary_inv
  obtain ⟨qi, rfl⟩ := dx.var_inv
  simp at qi
  subst qi
  obtain ⟨rfl, rfl⟩ := dy.literal_inv
  obtain ⟨rfl, rfl⟩ := args''.nil_inv
  rw [add_field] at op
  cases op
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl, rfl⟩

end MultiStarkSource.Aggregate.Leaf
