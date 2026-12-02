import Ix.Cert.MultiStarkSource.Leaf
import Mathlib.Tactic.IntervalCases

/-! # `StarkIO::read_byte_stream` at source level

`StarkIO::read_byte_stream(channel, idx, len)` reads `len` hinted bytes from an IO channel:
one at a time (`stark.io.read1`, checked by `UInt8::from_field`) while `len` is between 1 and
7, eight at a time (`stark.io.read8`, checked pairwise by `UInt8::from_fields`) from 8 on,
and builds the byte stream `Bytes::Stream = &Lists::Node<UInt8::U8>` of them. Nothing about
the hinted values is assumed; what the circuit fixes is the shape:
`read_byte_stream_spec` says that for `len < 2^32` every derivation extends the heap and
returns a stream of exactly `len` bytes (`Aiur.Library.Bytes.RepByteStream`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace MultiStarkSource.Aggregate.Leaf

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Mirrors (W)
open IxVM.Refinement (byteStreamEnum)

/-- **A byte stream** holding `bytes` in `h`. -/
abbrev Stream (h : Heap F) (bytes : List UInt8) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes ptr

theorem stream_nil_snoc (h : Heap F) :
    Stream (h ++ [.construct byteStreamEnum "Nil" []]) [] (.ptr (.enum byteStreamEnum) h.length) :=
  .nil (by simp)

theorem stream_cons_snoc {h : Heap F} {x : UInt8} {xs : List UInt8} {tail : SourceValue F}
    (hs : Stream h xs tail) :
    Stream (h ++ [.construct byteStreamEnum "Cons" [byteV x, tail]]) (x :: xs)
      (.ptr (.enum byteStreamEnum) h.length) :=
  .cons (by simp) rfl
    (Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum (Heap.Extends.snoc h _) hs)

/-- The stream node type's instance name. -/
theorem node_instance : instanceName [] "Lists::Node" (some [Ty.field]) = byteStreamEnum := by
  decide +kernel

/-- The cast of naturals below `2^32` into the field is injective. -/
theorem cast_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : (a : F) = (b : F)) : a = b :=
  Aiur.Library.U32.Goldilocks.compatible (show a < 3 * 4294967296 by omega)
    (show b < 3 * 4294967296 by omega) h

/-! ## The arms -/

/-- A disjunction of two patterns that bind nothing matches when either does. -/
theorem matchPattern_orElse_nil {world : World F} {types : Types} {heap : Heap F}
    {l r : Aiur.Generic.Pattern F} {v : SourceValue F} {a b : Prop} [Decidable a] [Decidable b]
    (hl : world.matchPattern types heap l v = .ok (if a then some [] else none))
    (hr : world.matchPattern types heap r v = .ok (if b then some [] else none)) :
    world.matchPattern types heap (.orElse l r { names := [], rightOrder := [] }) v =
      .ok (if a ∨ b then some [] else none) := by
  simp only [World.matchPattern] at hl hr ⊢
  rw [matchPatternWith]
  by_cases ha : a <;> by_cases hb : b <;>
    simp [ha, hb, hl, hr, bind, Except.bind, pure, Except.pure, Except.map, reorderBindings]

/-- The arm `1 | 2 | 3 | 4 | 5 | 6 | 7`. -/
def lit17 : Aiur.Generic.Pattern F :=
  .orElse (.orElse (.orElse (.orElse (.orElse (.orElse (.literal 1) (.literal 2)
    { names := [], rightOrder := [] }) (.literal 3) { names := [], rightOrder := [] })
    (.literal 4) { names := [], rightOrder := [] }) (.literal 5)
    { names := [], rightOrder := [] }) (.literal 6) { names := [], rightOrder := [] })
    (.literal 7) { names := [], rightOrder := [] }

/-- Which of `1 … 7` a field element is. -/
def Small (x : F) : Prop :=
  (((((1 = x ∨ 2 = x) ∨ 3 = x) ∨ 4 = x) ∨ 5 = x) ∨ 6 = x) ∨ 7 = x

instance (x : F) : Decidable (Small x) := by unfold Small; infer_instance

theorem matchPattern_lit17 {world : World F} {types : Types} {heap : Heap F} (x : F) :
    world.matchPattern types heap lit17 (.field x) =
      .ok (if Small x then some [] else none) := by
  unfold lit17 Small
  exact matchPattern_orElse_nil (matchPattern_orElse_nil (matchPattern_orElse_nil
    (matchPattern_orElse_nil (matchPattern_orElse_nil (matchPattern_orElse_nil
      (matchPattern_literal _ _ _) (matchPattern_literal _ _ _)) (matchPattern_literal _ _ _))
      (matchPattern_literal _ _ _)) (matchPattern_literal _ _ _)) (matchPattern_literal _ _ _))
    (matchPattern_literal _ _ _)

/-- **The arms of `read_byte_stream`**: `0`, then `1 … 7`, then the rest. -/
theorem select_len {world : World F} {types : Types} {heap : Heap F} {x : F}
    {b0 b1 b2 body : Aiur.Generic.Expr F} {bs : Environment F Nat}
    (h : SourceSemantics.selectArm world types heap (.field x)
      [(.literal 0, b0), (lit17, b1), (.wildcard, b2)] =
      .ok (some (bs, body))) :
    bs = [] ∧ ((x = 0 ∧ body = b0) ∨ (x ≠ 0 ∧ Small x ∧ body = b1) ∨
      (x ≠ 0 ∧ ¬Small x ∧ body = b2)) := by
  rcases selectArm_literal_inv h with ⟨hv, rfl, rfl⟩ | ⟨hv, h'⟩
  · exact ⟨rfl, .inl ⟨Value.field.inj hv, rfl⟩⟩
  · have hx : x ≠ 0 := fun e => hv (by rw [e])
    rw [SourceSemantics.selectArm, matchPattern_lit17] at h'
    by_cases hs : Small x
    · simp only [hs, ite_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, .inr (.inl ⟨hx, hs, h'.2.symm⟩)⟩
    · simp only [hs, ite_false, bind, Except.bind] at h'
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv h'
      exact ⟨rfl, .inr (.inr ⟨hx, hs, rfl⟩)⟩

theorem sub_field (a b : F) :
    evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl

/-! ## The stream -/

/-- **`StarkIO::read_byte_stream(channel, idx, len)`** builds a stream of exactly `len`
bytes, in an extension of the heap. -/
theorem read_byte_stream_spec : ∀ (n : Nat) {ch idx r : SourceValue F} {h h' : Heap F},
    n < 4294967296 →
    EvalFn W "StarkIO::read_byte_stream" [ch, idx, .field (n : F)] h r h' →
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length = n ∧ Stream h' bytes r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ch idx r h h' hn ev
  have body := ev.function_inv MultiStarkSource.Aggregate.StarkIO.read_byte_stream.lookup
    (by simp [MultiStarkSource.Aggregate.StarkIO.read_byte_stream, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.StarkIO.read_byte_stream] at body
  obtain ⟨v0, m1, bs2, bd3, d4, sel5, d6⟩ := body.matchValue_inv
  obtain ⟨l7, rfl⟩ := d4.var_inv
  simp at l7
  subst l7
  obtain ⟨rfl, hsel⟩ := select_len (b1 := _) (by exact sel5)
  rcases hsel with ⟨h0, rfl⟩ | ⟨h0, -, rfl⟩ | ⟨h0, hs, rfl⟩
  · -- `len = 0`: the empty stream
    have hn0 : n = 0 := cast_inj hn (by omega) (by simpa using h0)
    subst hn0
    obtain ⟨inp, mid, dc, rfl, rfl⟩ := d6.store_inv
    obtain ⟨vs, args, rfl⟩ := dc.construct_inv
    obtain ⟨rfl, rfl⟩ := args.nil_inv
    simp only [node_instance, Value.type]
    exact ⟨Heap.Extends.snoc _ _, [], rfl, stream_nil_snoc _⟩
  · -- `1 ≤ len ≤ 7`: one hinted byte, then the rest
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at h0
      · exact hp
    obtain ⟨v8, m9, bs10, d11, mt12, d13⟩ := d6.letValue_inv
    obtain ⟨inp, c, dk, -, rfl⟩ := d11.hint_inv
    obtain ⟨vs14, args15, rfl⟩ := dk.tuple_inv
    obtain ⟨_, _, _, rfl, d16, args17⟩ := args15.cons_inv
    obtain ⟨-, rfl⟩ := d16.var_inv
    obtain ⟨_, _, _, rfl, d18, args19⟩ := args17.cons_inv
    obtain ⟨-, rfl⟩ := d18.var_inv
    obtain ⟨rfl, rfl⟩ := args19.nil_inv
    obtain ⟨ys20, -, hl21, ml22⟩ := matchPattern_array_inv mt12
    rcases ys20 with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp at hl21
    simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml22
    subst ml22
    obtain ⟨v23, m24, bs25, d26, mt27, d28⟩ := d13.letValue_inv
    obtain ⟨vs29, m30, args31, callee32⟩ := d26.call_inv
    obtain ⟨_, _, _, rfl, d33, args34⟩ := args31.cons_inv
    obtain ⟨l35, rfl⟩ := d33.var_inv
    simp at l35
    subst l35
    obtain ⟨_, _, _, rfl, d36, args37⟩ := args34.cons_inv
    obtain ⟨x38, y39, m40, d41, d42, op43⟩ := d36.binary_inv
    obtain ⟨-, rfl⟩ := d41.var_inv
    obtain ⟨rfl, rfl⟩ := d42.literal_inv
    obtain ⟨_, _, _, rfl, d44, args45⟩ := args37.cons_inv
    obtain ⟨x46, y47, m48, d49, d50, op51⟩ := d44.binary_inv
    obtain ⟨l52, rfl⟩ := d49.var_inv
    simp at l52
    subst l52
    obtain ⟨rfl, rfl⟩ := d50.literal_inv
    obtain ⟨rfl, rfl⟩ := args45.nil_inv
    rw [sub_field] at op51
    cases op51
    rw [instanceName_plain_some] at callee32
    have hcast : ((n : F) - 1) = ((n - 1 : Nat) : F) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast] at callee32
    obtain ⟨ext1, bytes, hlen, rep⟩ := ih (n - 1) (by omega) (by omega) callee32
    rw [matchPattern_bind] at mt27
    simp only [Except.ok.injEq, Option.some.injEq] at mt27
    subst mt27
    obtain ⟨inp53, mid54, dc55, rfl, rfl⟩ := d28.store_inv
    obtain ⟨vs56, args57, rfl⟩ := dc55.construct_inv
    obtain ⟨_, _, _, rfl, d58, args59⟩ := args57.cons_inv
    obtain ⟨vs60, m61, args62, callee63⟩ := d58.call_inv
    obtain ⟨_, _, _, rfl, d64, args65⟩ := args62.cons_inv
    obtain ⟨l66, rfl⟩ := d64.var_inv
    simp at l66
    subst l66
    obtain ⟨rfl, rfl⟩ := args65.nil_inv
    rw [instanceName_plain_some] at callee63
    obtain ⟨b, rfl, rfl, rfl⟩ := u8_fromField callee63
    obtain ⟨_, _, _, rfl, d67, args68⟩ := args59.cons_inv
    obtain ⟨l69, rfl⟩ := d67.var_inv
    simp at l69
    subst l69
    obtain ⟨rfl, rfl⟩ := args68.nil_inv
    simp only [node_instance, Value.type]
    refine ⟨ext1.trans (Heap.Extends.snoc _ _), b :: bytes,
      by simp only [List.length_cons, hlen]; omega, ?_⟩
    exact stream_cons_snoc rep
  · -- `len ≥ 8`: eight hinted bytes, then the rest
    have hn8 : 8 ≤ n := by
      by_contra hlt
      have hlt' : n < 8 := by omega
      interval_cases n <;> simp [Small] at h0 hs
    obtain ⟨v8, m9, bs10, d11, mt12, d13⟩ := d6.letValue_inv
    obtain ⟨inp, c, dk, -, rfl⟩ := d11.hint_inv
    obtain ⟨vs14, args15, rfl⟩ := dk.tuple_inv
    obtain ⟨_, _, _, rfl, d16, args17⟩ := args15.cons_inv
    obtain ⟨-, rfl⟩ := d16.var_inv
    obtain ⟨_, _, _, rfl, d18, args19⟩ := args17.cons_inv
    obtain ⟨-, rfl⟩ := d18.var_inv
    obtain ⟨rfl, rfl⟩ := args19.nil_inv
    obtain ⟨ys20, -, hl21, ml22⟩ := matchPattern_array_inv mt12
    rcases ys20 with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ |
      ⟨y7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl21
    simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml22
    subst ml22
    obtain ⟨p0, n0, bs0, dx0, mt0, d0⟩ := d13.letValue_inv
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
    obtain ⟨c0, c1, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee0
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
    obtain ⟨c2, c3, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee1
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
    obtain ⟨c4, c5, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee2
    obtain ⟨zs2, hp2, hl2, ml2⟩ := matchPattern_tuple_inv mt2
    rcases zs2 with _ | ⟨z4, _ | ⟨z5, _ | ⟨_, _⟩⟩⟩ <;> simp at hl2
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp2
    rcases hp2 with ⟨rfl, rfl⟩
    simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
    subst ml2
    obtain ⟨p3, n3, bs3, dx3, mt3, d3⟩ := d2.letValue_inv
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
    obtain ⟨c6, c7, rfl, rfl, rfl, rfl⟩ := u8_fromFields callee3
    obtain ⟨zs3, hp3, hl3, ml3⟩ := matchPattern_tuple_inv mt3
    rcases zs3 with _ | ⟨z6, _ | ⟨z7, _ | ⟨_, _⟩⟩⟩ <;> simp at hl3
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp3
    rcases hp3 with ⟨rfl, rfl⟩
    simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml3
    subst ml3
    -- the rest of the stream
    obtain ⟨v23, m24, bs25, d26, mt27, d28⟩ := d3.letValue_inv
    obtain ⟨vs29, m30, args31, callee32⟩ := d26.call_inv
    obtain ⟨_, _, _, rfl, d33, args34⟩ := args31.cons_inv
    obtain ⟨l35, rfl⟩ := d33.var_inv
    simp at l35
    subst l35
    obtain ⟨_, _, _, rfl, d36, args37⟩ := args34.cons_inv
    obtain ⟨x38, y39, m40, d41, d42, op43⟩ := d36.binary_inv
    obtain ⟨-, rfl⟩ := d41.var_inv
    obtain ⟨rfl, rfl⟩ := d42.literal_inv
    obtain ⟨_, _, _, rfl, d44, args45⟩ := args37.cons_inv
    obtain ⟨x46, y47, m48, d49, d50, op51⟩ := d44.binary_inv
    obtain ⟨l52, rfl⟩ := d49.var_inv
    simp at l52
    subst l52
    obtain ⟨rfl, rfl⟩ := d50.literal_inv
    obtain ⟨rfl, rfl⟩ := args45.nil_inv
    rw [sub_field] at op51
    cases op51
    rw [instanceName_plain_some] at callee32
    have hcast : ((n : F) - 8) = ((n - 8 : Nat) : F) := by
      rw [Nat.cast_sub hn8, Nat.cast_ofNat]
    rw [hcast] at callee32
    obtain ⟨ext1, bytes, hlen, rep⟩ := ih (n - 8) (by omega) (by omega) callee32
    rw [matchPattern_bind] at mt27
    simp only [Except.ok.injEq, Option.some.injEq] at mt27
    subst mt27
    -- eight cells, the innermost (`c7`) stored first
    obtain ⟨_, _, e0, rfl, rfl⟩ := d28.store_inv
    obtain ⟨_, a0, rfl⟩ := e0.construct_inv
    obtain ⟨_, _, _, rfl, f0, a0'⟩ := a0.cons_inv
    obtain ⟨q0, rfl⟩ := f0.var_inv
    obtain ⟨_, _, _, rfl, g0, a0''⟩ := a0'.cons_inv
    obtain ⟨rfl, rfl⟩ := a0''.nil_inv
    obtain ⟨_, _, e1, rfl, rfl⟩ := g0.store_inv
    obtain ⟨_, a1, rfl⟩ := e1.construct_inv
    obtain ⟨_, _, _, rfl, f1, a1'⟩ := a1.cons_inv
    obtain ⟨q1, rfl⟩ := f1.var_inv
    obtain ⟨_, _, _, rfl, g1, a1''⟩ := a1'.cons_inv
    obtain ⟨rfl, rfl⟩ := a1''.nil_inv
    obtain ⟨_, _, e2, rfl, rfl⟩ := g1.store_inv
    obtain ⟨_, a2, rfl⟩ := e2.construct_inv
    obtain ⟨_, _, _, rfl, f2, a2'⟩ := a2.cons_inv
    obtain ⟨q2, rfl⟩ := f2.var_inv
    obtain ⟨_, _, _, rfl, g2, a2''⟩ := a2'.cons_inv
    obtain ⟨rfl, rfl⟩ := a2''.nil_inv
    obtain ⟨_, _, e3, rfl, rfl⟩ := g2.store_inv
    obtain ⟨_, a3, rfl⟩ := e3.construct_inv
    obtain ⟨_, _, _, rfl, f3, a3'⟩ := a3.cons_inv
    obtain ⟨q3, rfl⟩ := f3.var_inv
    obtain ⟨_, _, _, rfl, g3, a3''⟩ := a3'.cons_inv
    obtain ⟨rfl, rfl⟩ := a3''.nil_inv
    obtain ⟨_, _, e4, rfl, rfl⟩ := g3.store_inv
    obtain ⟨_, a4, rfl⟩ := e4.construct_inv
    obtain ⟨_, _, _, rfl, f4, a4'⟩ := a4.cons_inv
    obtain ⟨q4, rfl⟩ := f4.var_inv
    obtain ⟨_, _, _, rfl, g4, a4''⟩ := a4'.cons_inv
    obtain ⟨rfl, rfl⟩ := a4''.nil_inv
    obtain ⟨_, _, e5, rfl, rfl⟩ := g4.store_inv
    obtain ⟨_, a5, rfl⟩ := e5.construct_inv
    obtain ⟨_, _, _, rfl, f5, a5'⟩ := a5.cons_inv
    obtain ⟨q5, rfl⟩ := f5.var_inv
    obtain ⟨_, _, _, rfl, g5, a5''⟩ := a5'.cons_inv
    obtain ⟨rfl, rfl⟩ := a5''.nil_inv
    obtain ⟨_, _, e6, rfl, rfl⟩ := g5.store_inv
    obtain ⟨_, a6, rfl⟩ := e6.construct_inv
    obtain ⟨_, _, _, rfl, f6, a6'⟩ := a6.cons_inv
    obtain ⟨q6, rfl⟩ := f6.var_inv
    obtain ⟨_, _, _, rfl, g6, a6''⟩ := a6'.cons_inv
    obtain ⟨rfl, rfl⟩ := a6''.nil_inv
    obtain ⟨_, _, e7, rfl, rfl⟩ := g6.store_inv
    obtain ⟨_, a7, rfl⟩ := e7.construct_inv
    obtain ⟨_, _, _, rfl, f7, a7'⟩ := a7.cons_inv
    obtain ⟨q7, rfl⟩ := f7.var_inv
    obtain ⟨_, _, _, rfl, g7, a7''⟩ := a7'.cons_inv
    obtain ⟨qt, rfl⟩ := g7.var_inv
    obtain ⟨rfl, rfl⟩ := a7''.nil_inv
    simp at q0 q1 q2 q3 q4 q5 q6 q7 qt
    subst q0 q1 q2 q3 q4 q5 q6 q7 qt
    simp only [node_instance, Value.type]
    refine ⟨?_, c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: bytes,
      by simp only [List.length_cons, hlen]; omega, ?_⟩
    · exact ext1.trans (Heap.Extends.iff_isPrefix.mpr (by simp))
    · exact stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc
        (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc rep)))))))

end MultiStarkSource.Aggregate.Leaf
