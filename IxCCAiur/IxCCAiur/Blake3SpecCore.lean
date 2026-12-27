import IxCCAiur.BlakeU8Spec
import Batteries.Tactic.OpenPrivate

/-! # Shared Internal Helpers & Dependency Bundles for `IxCCAiur.Blake3Spec` -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open private gByte u8f u32WordFieldsExpr from IxCCAiur.Blake3Core

section CoreHelpers

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

namespace Internal

theorem evalExpr_u32WordFields_inv {locals : Environment F Nat} {v : String}
    {w : UInt32} {h h' : Heap F} {r : SourceValue F}
    (lib : Blake3LibraryWorld world)
    (hl : locals.find? (·.1 == v) = some (v, wv w))
    (ev : EvalExpr world [] locals (u32WordFieldsExpr v) h r h') : h' = h := by
  have hu8 : ∀ x r' h1 h2, EvalFn world "UInt8::to_field" [x] h1 r' h2 → r' = x ∧ h2 = h1 := by
    intro x r' h1 h2 e
    obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_to_field rfl e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) b
    exact ⟨rfl, rfl⟩
  have hslot : ∀ (k : Nat) (hk : k < 4) (h1 h2 : Heap F) (rv : SourceValue F),
      EvalExpr world [] locals (u8f (.index (.var v) k)) h1 rv h2 → h2 = h1 := by
    intro k hk h1 h2 rv e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vt, evt, _⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evt
    exact (hu8 _ _ _ _ cal).2
  obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, _⟩ := evalExpr_array4_inv ev
  obtain rfl := hslot 0 (by omega) _ _ _ e0
  obtain rfl := hslot 1 (by omega) _ _ _ e1
  obtain rfl := hslot 2 (by omega) _ _ _ e2
  exact hslot 3 (by omega) _ _ _ e3


theorem node_ctor : constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum := by
  decide +kernel

theorem node_inst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum := by
  decide +kernel

theorem blockRead_ctor :
    constructorName [] (.named "Blake3::BlockRead" []) = "Blake3::BlockRead" := by
  decide +kernel

theorem layerNode_ctor :
    constructorName [] (.named "Blake3::LayerNode" []) = "Blake3::LayerNode" := by
  decide +kernel

theorem maybeDigest_ctor :
    constructorName [] (.named "Blake3::MaybeDigest" []) = "Blake3::MaybeDigest" := by
  decide +kernel


theorem evalExpr_construct_stream0_inv {locals : Environment F Nat} {ctor : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct "Lists::Node" (some [.field]) ctor []) h r h') :
    r = .construct byteStreamEnum ctor [] ∧ h' = h := by
  cases ev with
  | construct hargs =>
    cases hargs
    exact ⟨by rw [node_inst], rfl⟩

theorem evalExpr_construct_stream2_inv {locals : Environment F Nat} {ctor : String}
    {a b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct "Lists::Node" (some [.field]) ctor [a, b]) h r h') :
    ∃ va vb hm,
      EvalExpr world [] locals a h va hm ∧
      EvalExpr world [] locals b hm vb h' ∧
      r = .construct byteStreamEnum ctor [va, vb] := by
  cases ev with
  | construct hargs =>
    cases hargs with | cons ha t1 =>
    cases t1 with | cons hb t2 =>
    cases t2
    exact ⟨_, _, _, ha, hb, by rw [node_inst]⟩

theorem evalExpr_let_inv {locals : Environment F Nat}
    {p : Aiur.Generic.Pattern F} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue p e b) h r h') :
    ∃ v hm bs,
      EvalExpr world [] locals e h v hm ∧
      world.matchPattern [] hm p v = .ok (some bs) ∧
      EvalExpr world [] (bs ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb => exact ⟨_, _, _, hv, hm, hb⟩

omit [Field F] in
theorem match_construct0_same (world : World F) (h : Heap F) {t : Generic.Ty} {nm c : String}
    (ht : constructorName [] t = nm) :
    world.matchPattern [] h (.construct t c []) (.construct nm c []) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp [ht, matchListWith]

omit [Field F] in
theorem match_construct_ne_ctor (world : World F) (h : Heap F) {t : Generic.Ty}
    {nm c c' : String} {ps : List (Aiur.Generic.Pattern F)} {vs : List (SourceValue F)}
    (hne : c' ≠ c) :
    world.matchPattern [] h (.construct t c ps) (.construct nm c' vs) = .ok none := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp [bne_iff_ne, hne]

omit [Field F] in
theorem match_construct1_bind (world : World F) (h : Heap F) {t : Generic.Ty}
    {nm c x : String} {v : SourceValue F} (ht : constructorName [] t = nm) :
    world.matchPattern [] h (.construct t c [.bind x]) (.construct nm c [v]) =
      .ok (some [(x, v)]) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [ht, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_nil, List.attach_cons, List.attach_nil, List.map_nil,
    matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]
  rfl

omit [Field F] in
theorem match_construct2_bind (world : World F) (h : Heap F) {t : Generic.Ty}
    {nm c x y : String} {u v : SourceValue F} (ht : constructorName [] t = nm) :
    world.matchPattern [] h (.construct t c [.bind x, .bind y]) (.construct nm c [u, v]) =
      .ok (some [(x, u), (y, v)]) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [ht, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_nil, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

omit [Field F] in
theorem match_construct2_bind_wild (world : World F) (h : Heap F) {t : Generic.Ty}
    {nm c x : String} {u v : SourceValue F} (ht : constructorName [] t = nm) :
    world.matchPattern [] h (.construct t c [.bind x, .wildcard]) (.construct nm c [u, v]) =
      .ok (some [(x, u)]) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [ht, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_nil, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

omit [Field F] in
theorem match_tuple2_ll (world : World F) (h : Heap F) (a b x y : F) :
    world.matchPattern [] h (.tuple [.literal a, .literal b]) (.tuple [.field x, .field y]) =
      .ok (if a = x ∧ b = y then some [] else none) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [Aiur.Pattern.bindings, pure, Except.pure]
  by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]

omit [Field F] in
theorem match_tuple2_lw (world : World F) (h : Heap F) (a x : F) (y : SourceValue F) :
    world.matchPattern [] h (.tuple [.literal a, .wildcard]) (.tuple [.field x, y]) =
      .ok (if a = x then some [] else none) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [Aiur.Pattern.bindings, pure, Except.pure]
  by_cases ha : a = x <;> simp [ha]

omit [Field F] in
theorem match_tuple2_wl (world : World F) (h : Heap F) (b y : F) (x : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .literal b]) (.tuple [x, .field y]) =
      .ok (if b = y then some [] else none) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [Aiur.Pattern.bindings, pure, Except.pure]
  by_cases hb : b = y <;> simp [hb]

omit [Field F] in
theorem match_tuple2_ww (world : World F) (h : Heap F) (x y : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .wildcard]) (.tuple [x, y]) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

omit [Field F] in
theorem match_wildcard (world : World F) (h : Heap F) (v : SourceValue F) :
    world.matchPattern [] h .wildcard v = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h .wildcard v = _
  rw [matchPatternWith]
  rfl


theorem evalExpr_zeroU64_inv (lib : Blake3LibraryWorld world)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.repeat (gByte 0) 8) h r h') :
    r = u64v 0 ∧ h' = h := by
  obtain ⟨b, evb, rfl⟩ := evalExpr_repeat_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) evb
  exact ⟨by rw [u64v_zero]; simp, rfl⟩


theorem bIdx_ne_bIdx {m n : Nat} (hm : m < 32) (hn : n < 32) (hne : m ≠ n) :
    (s!"b{m}" == s!"b{n}") = false := by
  have hall : ((List.range 32).all fun i =>
      (List.range 32).all fun j => (i == j) || !(s!"b{i}" == s!"b{j}")) = true := by decide
  have h1 := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr hn)
  simp only [beq_false_of_ne hne, Bool.false_or, Bool.not_eq_true'] at h2
  exact h2


/-- Dependency bundle enabling `Blake3SpecStreams` to elaborate in parallel with
`Blake3SpecCompress` and `Blake3SpecBlocks`. -/
structure StreamDeps {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop where
  iv : ∀ {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::iv" [] h r h' →
    r = vecV Blake3.Pure.iv ∧ h' = h
  compress_init' : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len : Nat} {fl : UInt32}, len < 256 → fl.toNat < 256 → ∀ {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl) ∧ h' = h
  fields_is_zero_field : ∀ {x : F} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Fields::is_zero" [.field x] h r h' →
    r = .field (if x = 0 then 1 else 0) ∧ h' = h
  fields_is_zero : ∀ {n : Nat}, n < 1024 → ∀ {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Fields::is_zero" [.field (n : F)] h r h' →
    r = .field (if n = 0 then 1 else 0) ∧ h' = h
  match_zeros8_u64v : ∀ (h : Heap F) (c : UInt64),
    world.matchPattern [] h
        (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field)))) (u64v c) =
      .ok (if c = 0 then some [] else none)
  u64_is_zero : ∀ {c : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "UInt64::is_zero" [u64v c] h r h' →
    r = .field (if c = 0 then 1 else 0) ∧ h' = h
  u64_wrapping_succ : ∀ {c : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "UInt64::wrapping_succ" [u64v c] h r h' →
    r = u64v (c + 1) ∧ h' = h
  take_block : ∀ {inp r : SourceValue F} {bytes : List UInt8} {h h' : Heap F},
    Stream h bytes inp → EvalFn world "Blake3::take_block" [inp] h r h' →
    h' = h ∧ ((bytes.length < 64 ∧ r = .construct "Blake3::BlockRead" "Short" []) ∨
      (64 ≤ bytes.length ∧ ∃ tail,
        r = .construct "Blake3::BlockRead" "Full"
          [vecV (Blake3.Pure.blockWords (bytes.take 64)), tail] ∧
        Stream h (bytes.drop 64) tail))
  bytes_to_block : ∀ {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F},
    Stream h bytes acc → EvalFn world "Blake3::bytes_to_block" [acc] h r h' →
    h' = h ∧ 64 ≤ bytes.length ∧ r = vecV (Blake3.Pure.blockWords (bytes.take 64).reverse)
  pad_block : ∀ (n : Nat) {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F},
    n < 1024 → Stream h bytes acc →
    EvalFn world "Blake3::pad_block" [acc, .field (n : F)] h r h' →
    Heap.Extends h h' ∧ Stream h' (List.replicate n 0 ++ bytes) r

/-- Dependency bundle enabling `Blake3SpecMerkle` to elaborate in parallel with
`Blake3SpecCompress` and `Blake3SpecBlocks`. -/
structure MerkleDeps {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop where
  iv : ∀ {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::iv" [] h r h' →
    r = vecV Blake3.Pure.iv ∧ h' = h
  compress_init' : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len : Nat} {fl : UInt32}, len < 256 → fl.toNat < 256 → ∀ {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl) ∧ h' = h

end Internal

/-! ### `UInt32` Contracts -/

include lib in
theorem eval_u32_from_bytes {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_bytes" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_from_bytes rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_to_bytes {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::to_bytes" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_to_bytes rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_compact_field {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact_field" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_compact_field rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_from_fields {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [x] h r h') :
    ∃ c0 c1 c2 c3 : UInt8, r = w4 c0 c1 c2 c3 ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_from_fields rfl ev
  obtain ⟨vb0, vb1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vr0, vr1, _, _, evr0, evr1, cal1⟩ := evalExpr_call2_inv ev1
  obtain ⟨_, evx0, _⟩ := evalExpr_index_inv evr0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx0
  obtain ⟨_, evx1, _⟩ := evalExpr_index_inv evr1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx1
  obtain ⟨c0, c1, _, _, heq1, rfl⟩ := eval_u8_from_fields lib cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl⟩ := heq1
  obtain ⟨vb2, vb3, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨vr2, vr3, _, _, evr2, evr3, cal2⟩ := evalExpr_call2_inv ev2
  obtain ⟨_, evx2, _⟩ := evalExpr_index_inv evr2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx2
  obtain ⟨_, evx3, _⟩ := evalExpr_index_inv evr3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx3
  obtain ⟨c2, c3, _, _, heq2, rfl⟩ := eval_u8_from_fields lib cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl⟩ := heq2
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  exact ⟨c0, c1, c2, c3, rfl, rfl⟩

include lib in
theorem eval_u32_compact {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact" [w4 b0 b1 b2 b3] h r h') :
    r = .field ((Aiur.Library.Blake3.wordOfBytes b0 b1 b2 b3).toNat : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_compact rfl ev
  have hbyte : ∀ (i : Nat) (bi : UInt8) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (w4 b0 b1 b2 b3 : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] [("word", w4 b0 b1 b2 b3)] (u8f (.index (.var "word") i)) h1 rv h2 →
      rv = bv bi ∧ h2 = h1 := by
    intro i bi h1 h2 rv hpr e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
    obtain rfl := Except.ok.inj (hpr.symm.trans pr)
    exact eval_u8_to_field lib cal
  obtain ⟨va3, vb3, _, eva3, evb3, opAdd3⟩ := evalExpr_binary_inv body
  obtain ⟨va2, vb2, _, eva2, evb2, opAdd2⟩ := evalExpr_binary_inv eva3
  obtain ⟨va1, vb1, _, eva1, evb1, opAdd1⟩ := evalExpr_binary_inv eva2
  obtain ⟨rfl, rfl⟩ := hbyte 0 b0 _ _ _ (proj_w4_0 b0 b1 b2 b3) eva1
  obtain ⟨vc1, vd1, _, evc1, evd1, opMul1⟩ := evalExpr_binary_inv evb1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc1
  obtain ⟨rfl, rfl⟩ := hbyte 1 b1 _ _ _ (proj_w4_1 b0 b1 b2 b3) evd1
  obtain rfl := binop_mul opMul1
  obtain rfl := binop_add opAdd1
  obtain ⟨vc2, vd2, _, evc2, evd2, opMul2⟩ := evalExpr_binary_inv evb2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc2
  obtain ⟨rfl, rfl⟩ := hbyte 2 b2 _ _ _ (proj_w4_2 b0 b1 b2 b3) evd2
  obtain rfl := binop_mul opMul2
  obtain rfl := binop_add opAdd2
  obtain ⟨vc3, vd3, _, evc3, evd3, opMul3⟩ := evalExpr_binary_inv evb3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc3
  obtain ⟨rfl, rfl⟩ := hbyte 3 b3 _ _ _ (proj_w4_3 b0 b1 b2 b3) evd3
  obtain rfl := binop_mul opMul3
  obtain rfl := binop_add opAdd3
  refine ⟨?_, rfl⟩
  rw [Aiur.Library.Blake3.wordOfBytes_toNat]
  congr 1
  simp only [U32.pack]
  push_cast
  ring

include lib in
theorem eval_u32_compact_wv {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact" [wv a] h r h') :
    r = .field (a.toNat : F) ∧ h' = h := by
  have h1 := eval_u32_compact lib (b0 := (Blake3.Pure.wordBytes a)[0])
    (b1 := (Blake3.Pure.wordBytes a)[1]) (b2 := (Blake3.Pure.wordBytes a)[2])
    (b3 := (Blake3.Pure.wordBytes a)[3]) ev
  rwa [wv_bytes] at h1


include hc lib in
theorem eval_u32_xor_w4 {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor" [w4 a0 a1 a2 a3, w4 b0 b1 b2 b3] h r h') :
    r = w4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor rfl ev
  have hstep : ∀ (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (w4 a0 a1 a2 a3 : SourceValue F) i = .ok (bv ai) →
      projectValue (w4 b0 b1 b2 b3 : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] [("a", w4 a0 a1 a2 a3), ("b", w4 b0 b1 b2 b3)]
        (.call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = bv (ai ^^^ bi) ∧ h2 = h1 := by
    intro i ai bi h1 h2 rv hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor hc lib cal
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨rfl, rfl⟩ := hstep 0 a0 b0 _ _ _ (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) e0
  obtain ⟨rfl, rfl⟩ := hstep 1 a1 b1 _ _ _ (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) e1
  obtain ⟨rfl, rfl⟩ := hstep 2 a2 b2 _ _ _ (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) e2
  obtain ⟨rfl, rfl⟩ := hstep 3 a3 b3 _ _ _ (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) e3
  exact ⟨rfl, rfl⟩

include hc lib in
theorem eval_u32_xor {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor" [wv a, wv b] h r h') :
    r = wv (a ^^^ b) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_u32_xor_w4 hc lib ev
  refine ⟨?_, rfl⟩
  rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.xor_spec, wv_bytes, wv_bytes]


end CoreHelpers

end IxCC.AiurBackend.Blake3Spec
