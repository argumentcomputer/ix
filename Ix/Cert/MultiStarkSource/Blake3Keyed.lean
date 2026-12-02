import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.Blake3KeyedModel
import Ix.Cert.MultiStarkSource.Obs.StarkHash

set_option autoImplicit false

/-! # The keyed tree steps `StarkHash::b3_dk_next_layer` and `b3_dk_compress_layer`

The gadgets take a pointer `key_cv` to the derived context key and a layer stack
(`Blake3::Layer`, `IxVM.Refinement.Ingress.Stack`). Each parent node is one
`Blake3::compress_init(*key_cv, left ++ right, 0, 64, 68 + 8 * root)`, whose contract on the
aggregator's world `W` is IxVM's `compress_init_spec'` moved by the world transfer
(`compress_init_spec`). The specifications follow IxVM's proofs of `Blake3::next_layer` and
`Blake3::compress_layer` (`IxVM.Refinement.Ingress`, `Layer.lean`), the IV replaced by the key
and the parent flags by `MultiStarkSource.Keyed.parentFlags`:

* `next_layer_spec`: one pass computes `MultiStarkSource.Keyed.nlM`;
* `compress_layer_spec`: the whole reduction computes `MultiStarkSource.Keyed.clM`. -/

namespace MultiStarkSource.Aggregate.Keyed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open _root_.Blake3.Pure (CV compress)
open IxVM.Refinement.Ingress (Stack vecV u64v u64v_zero maybeV maybeV_none maybeV_some rootF
  vecV_eight vecV_append8 stack_push_inv stack_nil_inv stack_ne_nil stack_push_snoc binop_mul
  binop_add loadValue_extend)
open MultiStarkSource.Keyed (parentFlags parentCV nlM resM nlM_none_eq nlM_some_eq nlM_shape
  resM_length_lt clM clM_single clM_step)

/-- **`Blake3::compress_init`** in the aggregator's world: the BLAKE3 compression of its
inputs, leaving the heap. -/
theorem compress_init_spec {cv : CV} {m : _root_.Blake3.Pure.Block} {c : UInt64} {len : Nat}
    {fl : UInt32} (hlen : len < 256) (hfl : fl.toNat < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h') :
    r = vecV (compress cv m c len.toUInt32 fl) ∧ h' = h := by
  obtain ⟨cs, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev
  exact IxVM.Refinement.Ingress.compress_init_spec' hlen hfl ob

theorem parentFlags_field (root : Bool) :
    (((parentFlags root).toNat : Nat) : F) = 68 + 8 * rootF root := by
  cases root
  · show (((68 : UInt32).toNat : Nat) : F) = 68 + 8 * 0
    norm_num
  · show (((76 : UInt32).toNat : Nat) : F) = 68 + 8 * 1
    norm_num

theorem parentFlags_lt (root : Bool) : (parentFlags root).toNat < 256 := by
  cases root <;> decide

theorem load_key {h h' : Heap F} {kp v : SourceValue F} {key : CV} (ext : Heap.Extends h h')
    (hk : loadValue h kp = .ok (vecV key)) (ld : loadValue h' kp = .ok v) : v = vecV key :=
  (Except.ok.inj ((loadValue_extend ext hk).symm.trans ld)).symm

theorem resM_none {p : Option CV × List CV} (h : p.1 = none) : resM p = p.2 := by
  rcases p with ⟨_ | x, nl⟩
  · rfl
  · simp at h

theorem resM_some {p : Option CV × List CV} {x : CV} (h : p.1 = some x) :
    resM p = x :: p.2 := by
  rcases p with ⟨_ | y, nl⟩
  · simp at h
  · simp at h
    subst h
    rfl

/-! ## `StarkHash::b3_dk_next_layer` -/

/-- **`StarkHash::b3_dk_next_layer(key_cv, layer, digest, root)`** computes `nlM key`: the
pending value (as a `MaybeDigest`) and a pointer to the new layer. -/
theorem next_layer_obs (key : CV) {kp : SourceValue F} :
    ∀ (st : List CV) {d : CV} {root : Bool} {p r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    loadValue h kp = .ok (vecV key) → Stack h st p →
    ObsFn W "StarkHash::b3_dk_next_layer" [kp, p, vecV d, .field (rootF root)] h r h' cs →
    Heap.Extends h h' ∧ ∃ q, r = .tuple [maybeV (nlM key root st d).1, q] ∧
      Stack h' (nlM key root st d).2 q
  | [], d, root, p, r, h, h', cs, hk, hs, ev => by
    rcases Obs.«StarkHash::b3_dk_next_layer».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ld, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.refl _, p, rfl, hs⟩
    all_goals
      obtain ⟨d', rest', he, -, -⟩ := stack_push_inv hs ld
      cases he
  | other :: rest, d, root, p, r, h, h', cs, hk, hs, ev => by
    rcases Obs.«StarkHash::b3_dk_next_layer».obs ev with
      ⟨ld, -, -, -⟩ |
      ⟨xl, xo, m, cs1, nl, ld, ev1, hr, hh, -⟩ |
      ⟨xl, xo, m, cs1, nl, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
        x15, vfl, y, vd, m2, cs2, vk, m3, ld, ev1, hdig, ldn, opm, opa, ldk, evc, hr, hm3, hh,
        -⟩ |
      ⟨xl, xo, m, cs1, nl, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
        x15, vn, vd, m2, cs2, vk, m3, ld, ev1, hdig, ldn, hne, ldk, evc, hr, hm3, hh, -⟩
    · exact absurd (stack_nil_inv hs ld) (by simp)
    · -- the layer below pairs evenly: `d` is pending
      obtain ⟨d', rest', he, rfl, hq⟩ := stack_push_inv hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ext1, q', hq', hst'⟩ :=
        next_layer_obs key rest (d := other) (root := false) hk hq (by exact ev1)
      rcases hr' : nlM key false rest other with ⟨pend, nll⟩
      rw [hr'] at hq' hst'
      dsimp only at hq' hst'
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
      obtain ⟨hm, rfl⟩ := hq'
      obtain rfl := maybeV_none hm.symm
      subst hr hh
      rw [nlM_none_eq hr']
      exact ⟨ext1, _, rfl, hst'⟩
    · -- a value is left below: pair it with `d`; the new layer was empty
      obtain ⟨d', rest', he, rfl, hq⟩ := stack_push_inv hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ext1, q', hq', hst'⟩ :=
        next_layer_obs key rest (d := other) (root := false) hk hq (by exact ev1)
      rcases hr' : nlM key false rest other with ⟨pend, nll⟩
      rw [hr'] at hq' hst'
      dsimp only at hq' hst'
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
      obtain ⟨hm, rfl⟩ := hq'
      obtain ⟨last, rfl, hlast⟩ := maybeV_some hm.symm
      obtain rfl := load_key ext1 hk ldk
      obtain rfl := stack_nil_inv hst' ldn
      rw [vecV_eight] at hlast hdig
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hlast hdig
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hlast
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hdig
      obtain rfl := binop_mul opm
      obtain rfl := binop_add opa
      rw [← vecV_append8, ← u64v_zero, ← parentFlags_field root,
        show (64 : F) = ((64 : Nat) : F) by simp] at evc
      obtain ⟨rfl, rfl⟩ :=
        compress_init_spec (len := 64) (by norm_num) (parentFlags_lt root) evc.erase
      subst hr hm3 hh
      rw [nlM_some_eq hr', List.isEmpty_nil, Bool.and_true]
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, stack_push_snoc hst'⟩
    · -- a value is left below: pair it with `d`, below other parents
      obtain ⟨d', rest', he, rfl, hq⟩ := stack_push_inv hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ext1, q', hq', hst'⟩ :=
        next_layer_obs key rest (d := other) (root := false) hk hq (by exact ev1)
      rcases hr' : nlM key false rest other with ⟨pend, nll⟩
      rw [hr'] at hq' hst'
      dsimp only at hq' hst'
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
      obtain ⟨hm, rfl⟩ := hq'
      obtain ⟨last, rfl, hlast⟩ := maybeV_some hm.symm
      obtain rfl := load_key ext1 hk ldk
      have hnl : nll ≠ [] := stack_ne_nil hst' ldn hne
      rw [vecV_eight] at hlast hdig
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hlast hdig
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hlast
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hdig
      have h68 : (68 : F) = (((parentFlags false).toNat : Nat) : F) := by
        rw [parentFlags_field]
        simp [rootF]
      rw [← vecV_append8, ← u64v_zero, h68, show (64 : F) = ((64 : Nat) : F) by simp] at evc
      obtain ⟨rfl, rfl⟩ :=
        compress_init_spec (len := 64) (by norm_num) (parentFlags_lt false) evc.erase
      subst hr hm3 hh
      rw [nlM_some_eq hr', List.isEmpty_eq_false_iff.mpr hnl, Bool.and_false]
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, stack_push_snoc hst'⟩

/-- **`StarkHash::b3_dk_next_layer(key_cv, layer, digest, root)`**: on a key pointer to `key`
and a stack holding `st`, the result is the pending value of `nlM key root st digest` and a
stack holding its new layer, in an extension of the heap. -/
theorem next_layer_spec (key : CV) (st : List CV) {kp p : SourceValue F} {d : CV} {root : Bool}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_dk_next_layer" [kp, p, vecV d, .field (rootF root)] h r h')
    (hk : loadValue h kp = .ok (vecV key)) (hs : Stack h st p) :
    Heap.Extends h h' ∧ ∃ q, r = .tuple [maybeV (nlM key root st d).1, q] ∧
      Stack h' (nlM key root st d).2 q :=
  let ⟨_, ob⟩ := ev.observe
  next_layer_obs key st hk hs ob

/-! ## `StarkHash::b3_dk_compress_layer` -/

/-- The specification of `b3_dk_compress_layer` on a stack (top first). -/
def CLSpec (key : CV) (st : List CV) : Prop :=
  ∀ {kp p r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    loadValue h kp = .ok (vecV key) → Stack h st p →
    ObsFn W "StarkHash::b3_dk_compress_layer" [kp, p] h r h' cs →
    Heap.Extends h h' ∧ r = vecV (clM key st)

/-- One pass of `b3_dk_compress_layer`, given the specification on shorter stacks. -/
theorem cl_core (key : CV) (st : List CV)
    (ih : ∀ st' : List CV, st'.length < st.length → CLSpec key st') : CLSpec key st := by
  intro kp p r h h' cs hk hs ev
  rcases Obs.«StarkHash::b3_dk_compress_layer».obs ev with
    ⟨xr, xd, ld, ldr, hr, hh, -⟩ |
    ⟨xr, xd, v, m, cs1, nm, cs2, ld, ldr, hne, ev1, ev2, -⟩ |
    ⟨xr, xd, v, m, cs1, nm, xl, cs2, m2, ld, ldr, hne, ev1, hm2, ev2, -⟩
  · -- one value: it is the root
    obtain ⟨d, rest, rfl, rfl, hrest⟩ := stack_push_inv hs ld
    obtain rfl := stack_nil_inv hrest ldr
    subst hr hh
    exact ⟨Heap.Extends.refl _, by rw [clM_single]⟩
  · -- the pass leaves nothing pending
    obtain ⟨d, rest, rfl, rfl, hrest⟩ := stack_push_inv hs ld
    have hne' := stack_ne_nil hrest ldr hne
    obtain ⟨ext1, q', hq', hst'⟩ :=
      next_layer_obs key rest (d := d) (root := true) hk hrest (by exact ev1)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
    obtain ⟨hm, rfl⟩ := hq'
    have hnone := maybeV_none hm.symm
    have hlt := resM_length_lt key true d rest hne'
    rw [resM_none hnone] at hlt
    obtain ⟨ext2, rfl⟩ := ih (nlM key true rest d).2 (by simpa using hlt)
      (loadValue_extend ext1 hk) hst' ev2
    refine ⟨ext1.trans ext2, ?_⟩
    rw [clM_step key d rest hne', resM_none hnone]
  · -- the pass leaves a value pending: push it back on top
    obtain ⟨d, rest, rfl, rfl, hrest⟩ := stack_push_inv hs ld
    have hne' := stack_ne_nil hrest ldr hne
    obtain ⟨ext1, q', hq', hst'⟩ :=
      next_layer_obs key rest (d := d) (root := true) hk hrest (by exact ev1)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
    obtain ⟨hm, rfl⟩ := hq'
    obtain ⟨last, hsome, rfl⟩ := maybeV_some hm.symm
    have hlt := resM_length_lt key true d rest hne'
    rw [resM_some hsome] at hlt
    subst hm2
    obtain ⟨ext2, rfl⟩ := ih (last :: (nlM key true rest d).2) (by simpa using hlt)
      (loadValue_extend (ext1.trans (Heap.Extends.snoc _ _)) hk) (stack_push_snoc hst') ev2
    refine ⟨ext1.trans ((Heap.Extends.snoc _ _).trans ext2), ?_⟩
    rw [clM_step key d rest hne', resM_some hsome]

theorem compress_layer_le (key : CV) (N : Nat) : ∀ st : List CV, st.length ≤ N → CLSpec key st := by
  induction N with
  | zero =>
    intro st hst
    exact cl_core key st (fun st' hlt => absurd hlt (by omega))
  | succ N ih =>
    intro st hst
    exact cl_core key st (fun st' hlt => ih st' (by omega))

/-- **`StarkHash::b3_dk_compress_layer(key_cv, layer)`**: on a key pointer to `key` and a
stack holding `st`, the result is `clM key st`, the keyed BLAKE3 reduction of the layer, in an
extension of the heap. -/
theorem compress_layer_spec (key : CV) (st : List CV) {kp p r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_dk_compress_layer" [kp, p] h r h')
    (hk : loadValue h kp = .ok (vecV key)) (hs : Stack h st p) :
    Heap.Extends h h' ∧ r = vecV (clM key st) :=
  let ⟨_, ob⟩ := ev.observe
  compress_layer_le key st.length st (Nat.le_refl _) hk hs ob

end MultiStarkSource.Aggregate.Keyed
