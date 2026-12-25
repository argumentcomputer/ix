import Ix.Cert.MultiStarkSource.Blake3Keyed
import Ix.Cert.MultiStarkSource.Blake3KeyedHashModel

set_option autoImplicit false

/-! # The keyed hash `StarkHash::b3_dk_hash` at source level

The block loop `StarkHash::b3_dk_hash_blocks`, the byte loop `StarkHash::b3_dk_compress_chunks`
and its end `StarkHash::b3_dk_finish` follow IxVM's `Blake3::hash_blocks`,
`Blake3::compress_chunks` and `Blake3::finish` (`IxVM.Refinement.Ingress`, `Loop.lean`), with
the flag `DERIVE_KEY_MATERIAL = 64` added to every chunk block's flags and the key `key_cv`
in place of the IV at every chunk's start. Their specifications are against the model of
`MultiStarkSource.Keyed` (`finishK`, `hashBlocksK`):

* `finish_spec`: `b3_dk_finish` pushes `finishK`'s value; it has no generated path lemma (its
  scrutinee is a pair of fields matched against literal pairs) and is inverted here against
  its elaborated body;
* `compress_chunks_spec`: on the bytes after the last full block, the byte loop accumulates
  them and ends in `finishK`;
* `hash_blocks_spec`: `b3_dk_hash_blocks` pushes `hashBlocksK`'s chunk chaining values. The
  generated path lemma does not record which arms of the `(empty, at15)` match were not
  taken, so the body is inverted here;
* `hash_spec`: `b3_dk_hash(key_cv, input)` returns `digestCVWith key 64 input`, keyed BLAKE3
  in `derive_key` material mode (`MultiStarkSource.Keyed.hashModelK_spec`).

The library functions these call (`Blake3::take_block`, `pad_block`, `bytes_to_block`,
`compress_init`, `Fields::is_zero`, `UInt64::is_zero`, `UInt64::wrapping_succ`) are IxVM's,
moved to the aggregator's world `W` by `MultiStarkSource.Aggregate.Hash.toIxVMObs`. -/

namespace MultiStarkSource.Aggregate.Keyed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open _root_.Blake3.Pure (CV compress blockWords)
open IxVM.Refinement.Ingress (Stack vecV u64v u64v_zero stack_push_snoc stack_nil_snoc binop_mul
  binop_add binop_sub ok_inj loadValue_extend loadValue_snoc type_construct u64v_eq byte_zero_of
  u64_pack padded_block)
open MultiStarkSource.Keyed (kFlags kFlags_nat kFlags_lt finishK hashBlocksK hashModelK
  hashModelK_spec hashBlocksK_short hashBlocksK_last_block hashBlocksK_chunk_end
  hashBlocksK_step clM)

/-! ## Library functions in the aggregator's world -/

theorem take_block_k {inp r : SourceValue F} {bytes : List UInt8} {h h' : Heap F}
    {cs : List (Call F)} (hs : Leaf.Stream h bytes inp)
    (ev : ObsFn W "Blake3::take_block" [inp] h r h' cs) :
    h' = h ∧ ((bytes.length < 64 ∧ r = .construct "Blake3::BlockRead" "Short" []) ∨
      (64 ≤ bytes.length ∧ ∃ tail,
        r = .construct "Blake3::BlockRead" "Full" [vecV (blockWords (bytes.take 64)), tail] ∧
        Leaf.Stream h (bytes.drop 64) tail)) := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.take_block_spec hs ob

theorem pad_block_k (n : Nat) {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F}
    {cs : List (Call F)} (hn : n < 1024) (hs : Leaf.Stream h bytes acc)
    (ev : ObsFn W "Blake3::pad_block" [acc, .field (n : F)] h r h' cs) :
    Heap.Extends h h' ∧ Leaf.Stream h' (List.replicate n 0 ++ bytes) r := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.pad_block_spec n hn hs ob

theorem bytes_to_block_k {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F}
    {cs : List (Call F)} (hs : Leaf.Stream h bytes acc)
    (ev : ObsFn W "Blake3::bytes_to_block" [acc] h r h' cs) :
    h' = h ∧ 64 ≤ bytes.length ∧ r = vecV (blockWords (bytes.take 64).reverse) := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.bytes_to_block_spec hs ob

theorem u64_isZero_k {c : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::is_zero" [u64v c] h r h' cs) :
    r = .field (if c = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u64_isZero ob

theorem u64_wrappingSucc_k {c : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::wrapping_succ" [u64v c] h r h' cs) : r = u64v (c + 1) ∧ h' = h := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u64_wrappingSucc ob

theorem fields_isZero_k {n : Nat} (hn : n < 1024) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Fields::is_zero" [.field (n : F)] h r h' cs) :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.fields_isZero hn ob

theorem fields_isZero_k' {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field x] h r h' cs) :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.fields_isZero' ob

/-- `Blake3::compress_init` on chunk flags. -/
theorem compress_init_k {cv : CV} {m : _root_.Blake3.Pure.Block} {c : UInt64} {len : Nat}
    {fl : UInt32} (hlen : len < 256) (hfl : fl.toNat < 256) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h' cs) :
    r = vecV (compress cv m c len.toUInt32 fl) ∧ h' = h :=
  compress_init_spec hlen hfl ev.erase

/-! ## Expression-level helpers -/

theorem var_lookup {types : List (String × Aiur.Generic.Ty)} {locals : Environment F Nat}
    {n : String} {v : SourceValue F} (hl : locals.find? (·.1 == n) = some (n, v))
    {before after : Heap F} {r : SourceValue F} {c : List (Call F)}
    (d : ObsExpr W types locals (.var n) before r after c) : r = v ∧ after = before := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨((Prod.mk.inj (Option.some.inj (hl.symm.trans l))).2).symm, rfl⟩

theorem global_inv' {types : List (String × Aiur.Generic.Ty)} {locals : Environment F Nat}
    {name : String} {t : Aiur.Generic.Ty} {before after : Heap F} {r : SourceValue F}
    {calls : List (Call F)}
    (h : ObsExpr W types locals (.global name (some t)) before r after calls) :
    ∃ pattern body, W.constant name (t.subst types) = .ok pattern ∧
      Consts.toExpr pattern = .ok body ∧ ObsExpr W [] [] body before r after calls := by
  cases h with | global lookup interpreted value => exact ⟨_, _, lookup, interpreted, value⟩

/-- `UInt32::ZERO`'s pattern, as a Boolean test. -/
def isZeroWord (e : Except EvalError (Aiur.Generic.Pattern F)) : Bool :=
  match e with
  | .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) => true
  | _ => false

theorem eq_of_isZeroWord {e : Except EvalError (Aiur.Generic.Pattern F)}
    (h : isZeroWord e = true) : e = .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) := by
  unfold isZeroWord at h
  split at h
  · rfl
  · cases h

theorem zero_word_const :
    W.constant "UInt32::ZERO" (Aiur.Generic.Ty.subst [] (.array .field 4)) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) :=
  eq_of_isZeroWord (by decide +kernel)

/-- **`[UInt32::ZERO; 16]`** is sixteen zero words. -/
theorem zero_block_inv {locals : Environment F Nat}
    {before after : Heap F} {r : SourceValue F} {calls : List (Call F)}
    (h : ObsExpr W [] locals (.repeat (.global "UInt32::ZERO" (some (.array .field 4))) 16)
      before r after calls) :
    r = vecV (Vector.replicate 16 (0 : UInt32)) ∧ after = before := by
  obtain ⟨inp, dg, rfl⟩ := h.repeat_inv
  obtain ⟨pat, body, hc, he, db⟩ := global_inv' dg
  rw [zero_word_const] at hc
  cases hc
  rw [IxVM.Refinement.Ingress.zero_word_expr] at he
  cases he
  obtain ⟨w, dw, rfl⟩ := db.repeat_inv
  obtain ⟨rfl, rfl, rfl⟩ := dw.global_literal_inv Obs.Names.c9173999864893739538
  exact ⟨rfl, rfl⟩

theorem m_ll_00 (h : Heap F) :
    W.matchPattern [] h (.tuple [.literal 0, .literal 0]) (.tuple [.field 0, .field 0]) =
      .ok (some []) := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_literal, bind, Except.bind, pure, Except.pure]

theorem m_ll_x (h : Heap F) {x : F} (y : F) (hx : (0 : F) ≠ x) :
    W.matchPattern [] h (.tuple [.literal 0, .literal 0]) (.tuple [.field x, .field y]) =
      .ok none := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_literal, hx, bind, Except.bind, pure, Except.pure]

theorem m_ll_0y (h : Heap F) {y : F} (hy : (0 : F) ≠ y) :
    W.matchPattern [] h (.tuple [.literal 0, .literal 0]) (.tuple [.field 0, .field y]) =
      .ok none := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_literal, hy, bind, Except.bind, pure, Except.pure]

theorem m_lw_0 (h : Heap F) (y : F) :
    W.matchPattern [] h (.tuple [.literal 0, .wildcard]) (.tuple [.field 0, .field y]) =
      .ok (some []) := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_literal, matchPattern_wildcard, bind, Except.bind, pure,
    Except.pure]

theorem m_lw_x (h : Heap F) {x : F} (y : F) (hx : (0 : F) ≠ x) :
    W.matchPattern [] h (.tuple [.literal 0, .wildcard]) (.tuple [.field x, .field y]) =
      .ok none := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_literal, hx, bind, Except.bind, pure, Except.pure]

theorem m_ww (h : Heap F) (u v : SourceValue F) :
    W.matchPattern [] h (.tuple [.wildcard, .wildcard]) (.tuple [u, v]) = .ok (some []) := by
  rw [matchPattern_tuple]
  simp [matchListWith, matchPattern_wildcard, bind, Except.bind, pure, Except.pure]

theorem zeros_matches :
    MatchesConst W [] (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field))))
      (.tuple (List.replicate 8 (.field 0)) : SourceValue F) := by
  have g : MatchesConst W [] (.global "UInt8::BYTE_0" (some .field)) (.field (0 : F)) :=
    MatchesConst.global (s := source) Obs.Names.c9173999864893739538
  exact MatchesConst.array (.cons g (.cons g (.cons g (.cons g (.cons g (.cons g (.cons g
    (.cons g .nil))))))))

theorem natCast_ne_zero {k : Nat} (hk : k < 1024) (h0 : k ≠ 0) : (0 : F) ≠ (k : F) := by
  intro e
  apply h0
  exact IxVM_A.natCast_inj hk (by omega) (by simpa using e.symm)

theorem kFlags_field (s e r : Bool) :
    (((kFlags s e r).toNat : Nat) : F) =
      64 + (if s then 1 else 0) + 2 * (if e then 1 else 0) + 8 * (if r then 1 else 0) := by
  rw [kFlags_nat]
  cases s <;> cases e <;> cases r <;> norm_num

/-! ## `StarkHash::b3_dk_finish` -/

/-- **`StarkHash::b3_dk_finish`**: the end of the byte loop, against `finishK`. `byte_acc`
holds the last block's `k` bytes, last first; `chunk_index` counts the chunk's bytes. -/
theorem finish_spec {acc : List UInt8} {k j : Nat} {c : UInt64} {cv : CV}
    {layer : List CV} {accp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hk : k ≤ 63) (hj : j < 1024) (hkj : k ≤ j) (hacc : acc.length = k)
    (hs : Leaf.Stream h acc accp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : ObsFn W "StarkHash::b3_dk_finish"
      [accp, .field (k : F), .field (j : F), ccp, cvp, lp] h r h' cs) :
    Heap.Extends h h' ∧ Stack h' (finishK acc k j c cv layer).reverse r := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.StarkHash.b3_dk_finish.lookup
    (by simp [MultiStarkSource.Aggregate.StarkHash.b3_dk_finish, ControlLower.hasControl]) ev
  simp only [MultiStarkSource.Aggregate.StarkHash.b3_dk_finish] at d0
  obtain ⟨sv, m4, bs4, body, c7, c8, dsc, sel, db, rfl⟩ := d0.matchValue_inv
  obtain ⟨vs, asc, rfl⟩ := dsc.tuple_inv
  obtain ⟨u1, us1, n1, e1, f1, rfl, du1, au1, rfl⟩ := asc.cons_inv
  obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) du1
  obtain ⟨u2, us2, n2, e2, f2, rfl, du2, au2, rfl⟩ := au1.cons_inv
  obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) du2
  obtain ⟨rfl, rfl, rfl⟩ := au2.nil_inv
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero] at sel
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.cast_zero] at sel
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · rw [m_ll_00] at mt
        cases mt
        -- the first arm: the counter decides
        obtain ⟨cv0, m5, bs5, body5, c9, c10, dcc, sel5, db5, rfl⟩ := db.matchValue_inv
        obtain ⟨pc, dpc, ldc⟩ := dcc.load_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpc
        obtain rfl := ok_inj (hcc.symm.trans ldc)
        rcases selectArm_const_inv sel5 zeros_matches with ⟨hz, rfl, rfl⟩ | ⟨hnz, sel6⟩
        · -- a zero counter: the empty input's root block
          have hc0 : c = 0 := by
            rw [u64v_eq] at hz
            simp only [List.replicate, Value.tuple.injEq, List.cons.injEq, and_true] at hz
            obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hz
            have hp := u64_pack c
            rw [byte_zero_of e0, byte_zero_of e1, byte_zero_of e2, byte_zero_of e3,
              byte_zero_of e4, byte_zero_of e5, byte_zero_of e6, byte_zero_of e7] at hp
            exact UInt64.toNat_inj.mp (by rw [← hp]; rfl)
          subst hc0
          obtain ⟨cell, m9, dc, rfl, rfl⟩ := db5.store_inv
          obtain ⟨vs9, a9, rfl⟩ := dc.construct_inv
          obtain ⟨w1, ws1, n9, c17, c18, rfl, dw1, aw1, rfl⟩ := a9.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dw1
          obtain ⟨w2, ws2, n10, c19, c20, rfl, dw2, aw2, rfl⟩ := aw1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := aw2.nil_inv
          obtain ⟨vci, mci, cc1, cc2, aci, evci, rfl⟩ := dw2.call_inv
          rw [instanceName_plain_some] at evci
          obtain ⟨g1, gs1, ng1, c21, c22, rfl, dg1, ag1, rfl⟩ := aci.cons_inv
          obtain ⟨pg1, dpg1, ldg1⟩ := dg1.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpg1
          obtain rfl := ok_inj (hcv.symm.trans ldg1)
          obtain ⟨g2, gs2, ng2, c23, c24, rfl, dg2, ag2, rfl⟩ := ag1.cons_inv
          obtain ⟨rfl, rfl⟩ := zero_block_inv dg2
          obtain ⟨g3, gs3, ng3, c25, c26, rfl, dg3, ag3, rfl⟩ := ag2.cons_inv
          obtain ⟨pg3, dpg3, ldg3⟩ := dg3.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpg3
          obtain rfl := ok_inj (hcc.symm.trans ldg3)
          obtain ⟨g4, gs4, ng4, c27, c28, rfl, dg4, ag4, rfl⟩ := ag3.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := dg4.literal_inv
          obtain ⟨g5, gs5, ng5, c29, c30, rfl, dg5, ag5, rfl⟩ := ag4.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := dg5.literal_inv
          obtain ⟨rfl, rfl, rfl⟩ := ag5.nil_inv
          have hfl : (75 : F) = ((kFlags true true true).toNat : F) := by
            rw [kFlags_field]; norm_num
          rw [hfl, show (0 : F) = ((0 : Nat) : F) by simp] at evci
          obtain ⟨rfl, rfl⟩ := compress_init_k (len := 0) (by norm_num) (kFlags_lt _ _ _) evci
          refine ⟨Heap.Extends.snoc _ _, ?_⟩
          try rw [instanceName_plain_some]
          try rw [type_construct]
          have hmodel : finishK acc 0 0 0 cv layer =
              layer ++ [compress cv (blockWords []) 0 0 (kFlags true true true)] := by
            simp [finishK]
          rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append,
            Aiur.Library.Blake3.blockWords_nil]
          exact stack_push_snoc hl
        · -- a nonzero counter: nothing is pushed
          rcases selectArm_cons_inv sel6 with ⟨mt7, rfl⟩ | ⟨nm7, sel7⟩
          · rw [matchPattern_wildcard] at mt7
            cases mt7
            obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) db5
            have hc0 : c ≠ 0 := by
              rintro rfl
              exact hnz (u64v_zero.trans rfl)
            refine ⟨Heap.Extends.refl _, ?_⟩
            simpa [finishK, hc0] using hl
          · exact (selectArm_nil_inv sel7).elim
      · rw [m_ll_00] at nm
        cases nm
    · -- k = 0, j ≠ 0: the chunk's chaining value is the last block's
      have hj' := natCast_ne_zero hj hj0
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
      · rw [m_ll_0y _ hj'] at mt
        cases mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
        · rw [m_lw_0] at mt2
          cases mt2
          obtain ⟨cell, m5, dc, rfl, rfl⟩ := db.store_inv
          obtain ⟨vs5, a5, rfl⟩ := dc.construct_inv
          obtain ⟨w1, ws1, n5, c9, c10, rfl, dw1, aw1, rfl⟩ := a5.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dw1
          obtain ⟨w2, ws2, n6, c11, c12, rfl, dw2, aw2, rfl⟩ := aw1.cons_inv
          obtain ⟨p2, dp2, ld2⟩ := dw2.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dp2
          obtain rfl := ok_inj (hcv.symm.trans ld2)
          obtain ⟨rfl, rfl, rfl⟩ := aw2.nil_inv
          refine ⟨Heap.Extends.snoc _ _, ?_⟩
          try rw [instanceName_plain_some]
          try rw [type_construct]
          have hmodel : finishK acc 0 j c cv layer = layer ++ [cv] := by
            simp [finishK, hj0]
          rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact stack_push_snoc hl
        · rw [m_lw_0] at nm2
          cases nm2
  · -- k ≠ 0: the last block, padded
    have hk' := natCast_ne_zero (by omega) hk0
    rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
    · rw [m_ll_x _ _ hk'] at mt
      cases mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, sel3⟩
      · rw [m_lw_x _ _ hk'] at mt2
        cases mt2
      · rcases selectArm_cons_inv sel3 with ⟨mt3, rfl⟩ | ⟨nm3, sel4⟩
        · rw [m_ww] at mt3
          cases mt3
          obtain ⟨fv, m5, bs5, c9, c10, dfl, mt5, d5, rfl⟩ := db.letValue_inv
          obtain ⟨x1, y1, m6, c11, c12, dfa, dfz, opf, rfl⟩ := dfl.binary_inv
          obtain ⟨x2, y2, m7, c13, c14, d66, dmul1, op2, rfl⟩ := dfa.binary_inv
          obtain ⟨rfl, rfl, rfl⟩ := d66.literal_inv
          obtain ⟨x3, y3, m8, c15, c16, diz, d8, op3, rfl⟩ := dmul1.binary_inv
          obtain ⟨vz, mz, cz1, cz2, az, evz, rfl⟩ := diz.call_inv
          rw [instanceName_plain_some] at evz
          obtain ⟨z1, zs1, nz, c17, c18, rfl, dz1, azz, rfl⟩ := az.cons_inv
          obtain ⟨pz, dpz, ldz⟩ := dz1.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpz
          obtain rfl := ok_inj (hcc.symm.trans ldz)
          obtain ⟨rfl, rfl, rfl⟩ := azz.nil_inv
          obtain ⟨rfl, rfl⟩ := u64_isZero_k evz
          obtain ⟨rfl, rfl, rfl⟩ := d8.literal_inv
          obtain rfl := binop_mul op3
          obtain rfl := binop_add op2
          obtain ⟨vf, mf, cf1, cf2, af, evf, rfl⟩ := dfz.call_inv
          rw [instanceName_plain_some] at evf
          obtain ⟨f1, fs1, nf, c21, c22, rfl, dsub, afs, rfl⟩ := af.cons_inv
          obtain ⟨s1, s2, ms, c23, c24, dci, dbi, ops, rfl⟩ := dsub.binary_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dci
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dbi
          obtain rfl := binop_sub ops
          obtain ⟨rfl, rfl, rfl⟩ := afs.nil_inv
          rw [show ((j : F) - (k : F)) = ((j - k : Nat) : F) by push_cast [Nat.cast_sub hkj]; ring]
            at evf
          obtain ⟨rfl, rfl⟩ := fields_isZero_k (by omega) evf
          obtain rfl := binop_add opf
          rw [matchPattern_bind] at mt5
          cases mt5
          obtain ⟨bv5, m10, bs6, c25, c26, dblk, mt6, d6, rfl⟩ := d5.letValue_inv
          obtain ⟨vb, mb, cb1, cb2, ab, evb, rfl⟩ := dblk.call_inv
          rw [instanceName_plain_some] at evb
          obtain ⟨pv, pvs, np, c27, c28, rfl, dpad, apad, rfl⟩ := ab.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := apad.nil_inv
          obtain ⟨vp, mp, cp1, cp2, ap, evp, rfl⟩ := dpad.call_inv
          rw [instanceName_plain_some] at evp
          obtain ⟨a1, as1, na, c29, c30, rfl, da1, aa1, rfl⟩ := ap.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) da1
          obtain ⟨a2, as2, nb, c31, c32, rfl, da2, aa2, rfl⟩ := aa1.cons_inv
          obtain ⟨l64, sk, msub, c33, c34, d64, dbk, opsub, rfl⟩ := da2.binary_inv
          obtain ⟨rfl, rfl, rfl⟩ := d64.literal_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dbk
          obtain rfl := binop_sub opsub
          obtain ⟨rfl, rfl, rfl⟩ := aa2.nil_inv
          rw [show (64 : F) - (k : F) = ((64 - k : Nat) : F) by
            push_cast [Nat.cast_sub (by omega : k ≤ 64)]; ring] at evp
          obtain ⟨ext1, hpad⟩ := pad_block_k (64 - k) (by omega) hs evp
          obtain ⟨rfl, hle, rfl⟩ := bytes_to_block_k hpad evb
          rw [matchPattern_bind] at mt6
          cases mt6
          obtain ⟨cell, m11, dc, rfl, rfl⟩ := d6.store_inv
          obtain ⟨vs7, a7, rfl⟩ := dc.construct_inv
          obtain ⟨w1, ws1, n7, c35, c36, rfl, dw1, aw1, rfl⟩ := a7.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dw1
          obtain ⟨w2, ws2, n8, c37, c38, rfl, dci2, aw2, rfl⟩ := aw1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := aw2.nil_inv
          obtain ⟨vci, mci, cc1, cc2, aci, evci, rfl⟩ := dci2.call_inv
          rw [instanceName_plain_some] at evci
          obtain ⟨g1, gs1, ng1, c39, c40, rfl, dg1, ag1, rfl⟩ := aci.cons_inv
          obtain ⟨pg1, dpg1, ldg1⟩ := dg1.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpg1
          obtain rfl := ok_inj ((loadValue_extend ext1 hcv).symm.trans ldg1)
          obtain ⟨g2, gs2, ng2, c41, c42, rfl, dg2, ag2, rfl⟩ := ag1.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dg2
          obtain ⟨g3, gs3, ng3, c43, c44, rfl, dg3, ag3, rfl⟩ := ag2.cons_inv
          obtain ⟨pg3, dpg3, ldg3⟩ := dg3.load_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dpg3
          obtain rfl := ok_inj ((loadValue_extend ext1 hcc).symm.trans ldg3)
          obtain ⟨g4, gs4, ng4, c45, c46, rfl, dg4, ag4, rfl⟩ := ag3.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dg4
          obtain ⟨g5, gs5, ng5, c47, c48, rfl, dg5, ag5, rfl⟩ := ag4.cons_inv
          obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) dg5
          obtain ⟨rfl, rfl, rfl⟩ := ag5.nil_inv
          have hfl : ((66 : F) + (if c = 0 then 1 else 0) * 8 + (if j - k = 0 then 1 else 0)) =
              ((kFlags (decide (j - k = 0)) true (decide (c = 0))).toNat : F) := by
            rw [kFlags_field]
            by_cases hc : c = 0 <;> by_cases hjk : j - k = 0 <;> simp [hc, hjk] <;> norm_num
          rw [hfl] at evci
          obtain ⟨rfl, rfl⟩ := compress_init_k (len := k) (by omega) (kFlags_lt _ _ _) evci
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_⟩
          try rw [instanceName_plain_some]
          try rw [type_construct]
          have hmodel : finishK acc k j c cv layer =
              layer ++ [compress cv (blockWords acc.reverse) c k.toUInt32
                (kFlags (decide (j - k = 0)) true (decide (c = 0)))] := by
            simp [finishK, hk0]
          rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append,
            ← padded_block acc k hacc (by omega)]
          exact stack_push_snoc (hl.mono ext1)
        · exact (selectArm_nil_inv sel4).elim

/-! ## `StarkHash::b3_dk_compress_chunks` on the last bytes -/

/-- **`StarkHash::b3_dk_compress_chunks`** on fewer bytes than are left in the block: the bytes
accumulate, last first, and `b3_dk_finish` ends the block. -/
theorem compress_chunks_spec : ∀ (bytes acc : List UInt8) {k j : Nat} {c : UInt64}
    {cv : CV} {layer : List CV} {inp accp ccp cvp lp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    k + bytes.length ≤ 63 → j + bytes.length < 1024 → k ≤ j → acc.length = k →
    Leaf.Stream h bytes inp → Leaf.Stream h acc accp → loadValue h ccp = .ok (u64v c) →
    loadValue h cvp = .ok (vecV cv) → Stack h layer.reverse lp →
    ObsFn W "StarkHash::b3_dk_compress_chunks"
      [inp, accp, .field (k : F), .field (j : F), ccp, cvp, lp] h r h' cs →
    Heap.Extends h h' ∧ Stack h' (finishK (bytes.reverse ++ acc)
      (k + bytes.length) (j + bytes.length) c cv layer).reverse r
  | [], acc, k, j, c, cv, layer, inp, accp, ccp, cvp, lp, r, h, h', cs, hk, hj, hkj, hacc, hs,
      hsa, hcc, hcv, hl, ev => by
    rcases Obs.«StarkHash::b3_dk_compress_chunks».obs ev with ⟨cs23, ld12, ev25, -⟩ |
      ⟨x_head, x_rest, cs1, v1, v2, m1, ld12, -⟩
    · simpa using finish_spec (by simp at hk; omega) (by simp at hj; omega) hkj hacc hsa hcc hcv
        hl ev25
    · rcases IxVM.Refinement.Ingress.stream_inv hs ld12 with ⟨-, hv⟩ | ⟨x, xs, tail, he, -⟩
      · simp at hv
      · cases he
  | x :: xs, acc, k, j, c, cv, layer, inp, accp, ccp, cvp, lp, r, h, h', cs, hk, hj, hkj, hacc,
      hs, hsa, hcc, hcv, hl, ev => by
    rcases Obs.«StarkHash::b3_dk_compress_chunks».obs ev with ⟨cs23, ld12, ev25, -⟩ |
      ⟨x_head, x_rest, cs1, v1, v2, m1, ld12, hm1, op1, op2, ev1, -⟩
    · rcases IxVM.Refinement.Ingress.stream_inv hs ld12 with ⟨he, -⟩ | ⟨x', xs', tail, -, hv, -⟩
      · cases he
      · simp at hv
    · rcases IxVM.Refinement.Ingress.stream_inv hs ld12 with ⟨he, -⟩ |
        ⟨x', xs', tail, he, hv, htail⟩
      · cases he
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨-, -, hargs⟩ := Value.construct.inj hv
        obtain ⟨rfl, hargs2⟩ := List.cons.inj hargs
        obtain ⟨rfl, -⟩ := List.cons.inj hargs2
        subst hm1
        obtain rfl := binop_add op1
        obtain rfl := binop_add op2
        rw [show (k : F) + 1 = ((k + 1 : Nat) : F) by push_cast; ring,
          show (j : F) + 1 = ((j + 1 : Nat) : F) by push_cast; ring] at ev1
        have ext := Heap.Extends.snoc h
          (.construct IxVM.Refinement.byteStreamEnum "Cons" [Leaf.byteV x, accp])
        obtain ⟨ext2, hst⟩ := compress_chunks_spec xs (x :: acc) (k := k + 1) (j := j + 1)
          (by simp at hk; omega) (by simp at hj; omega) (by omega) (by simp [hacc])
          (htail.mono ext) (Leaf.stream_cons_snoc hsa) (loadValue_extend ext hcc)
          (loadValue_extend ext hcv) (hl.mono ext) ev1
        refine ⟨ext.trans ext2, ?_⟩
        have e1 : (x :: xs).reverse ++ acc = xs.reverse ++ x :: acc := by simp
        have e2 : k + (x :: xs).length = k + 1 + xs.length := by simp; omega
        have e3 : j + (x :: xs).length = j + 1 + xs.length := by simp; omega
        rw [e1, e2, e3]
        exact hst

/-! ## `StarkHash::b3_dk_hash_blocks` -/

theorem stream_mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : Leaf.Stream h bytes ptr) : Leaf.Stream h' bytes ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ IxVM.Refinement.byteStreamEnum ext hs

theorem none_lit1_wild {h : Heap F} {u v : SourceValue F}
    (nm : W.matchPattern [] h (.tuple [.literal 1, .wildcard]) (.tuple [u, v]) = .ok none) :
    u ≠ .field 1 := by
  intro hu
  subst hu
  rw [matchPattern_tuple] at nm
  simp [matchListWith, matchPattern_literal, matchPattern_wildcard, bind, Except.bind, pure,
    Except.pure] at nm

theorem none_wild_lit1 {h : Heap F} {u v : SourceValue F}
    (nm : W.matchPattern [] h (.tuple [.wildcard, .literal 1]) (.tuple [u, v]) = .ok none) :
    v ≠ .field 1 := by
  intro hv
  subst hv
  rw [matchPattern_tuple] at nm
  simp [matchListWith, matchPattern_literal, matchPattern_wildcard, bind, Except.bind, pure,
    Except.pure] at nm

theorem byteStream_constructorName :
    constructorName [] (.named "Lists::Node" [.field]) = IxVM.Refinement.byteStreamEnum := by
  decide +kernel

/-- The value `empty` of `b3_dk_hash_blocks`: whether the stream after the block is empty. -/
theorem empty_inv {locals : Environment F Nat} {tail : SourceValue F} {rest : List UInt8}
    {h h' : Heap F} {v : SourceValue F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == "rest") = some ("rest", tail)) (hs : Leaf.Stream h rest tail)
    (d : ObsExpr W [] locals
      (.matchValue (.load (.var "rest"))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], .literal 1), (.wildcard, .literal 0)])
      h v h' cs) :
    v = .field (if rest = [] then 1 else 0) ∧ h' = h := by
  obtain ⟨ve, me, bse, bodye, ce1, ce2, de, sele, dbe, rfl⟩ := d.matchValue_inv
  obtain ⟨pe, dpe, lde⟩ := de.load_inv
  obtain ⟨rfl, rfl⟩ := var_lookup hl dpe
  rcases IxVM.Refinement.Ingress.stream_inv hs lde with ⟨hnil, rfl⟩ | ⟨x, xs, tl, hcons, rfl, -⟩
  · rcases selectArm_cons_inv sele with ⟨-, rfl⟩ | ⟨nm, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dbe.literal_inv
      simp [hnil]
    · exact absurd (by rw [byteStream_constructorName])
        (matchPattern_construct_none (by trivial) nm [] rfl)
  · rcases selectArm_cons_inv sele with ⟨mt, rfl⟩ | ⟨-, sel2⟩
    · obtain ⟨vs, hv, -, -⟩ := matchPattern_construct_inv mt
      simp at hv
    · rcases selectArm_cons_inv sel2 with ⟨-, rfl⟩ | ⟨-, sel3⟩
      · obtain ⟨rfl, rfl, rfl⟩ := dbe.literal_inv
        simp [hcons]
      · exact (selectArm_nil_inv sel3).elim

/-- The specification of `b3_dk_hash_blocks` on a byte list (see `hash_blocks_spec`). -/
def HBSpec (key : CV) (kp : SourceValue F) (bytes : List UInt8) : Prop :=
  ∀ {n : Nat} {c : UInt64} {cv : CV} {layer : List CV} {inp ccp cvp lp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    n ≤ 15 → loadValue h kp = .ok (vecV key) → Leaf.Stream h bytes inp →
    loadValue h ccp = .ok (u64v c) → loadValue h cvp = .ok (vecV cv) →
    Stack h layer.reverse lp →
    ObsFn W "StarkHash::b3_dk_hash_blocks" [kp, inp, .field (n : F), ccp, cvp, lp] h r h' cs →
    Heap.Extends h h' ∧ Stack h' (hashBlocksK key bytes n c cv layer).reverse r

/-- The chaining value of a full block, as `b3_dk_hash_blocks` computes it. -/
abbrev blockCV (bytes : List UInt8) (n : Nat) (c : UInt64) (cv : CV) : CV :=
  compress cv (blockWords (bytes.take 64)) c (Nat.toUInt32 64)
    (kFlags (decide (n = 0)) ((bytes.drop 64).isEmpty || decide (n = 15))
      ((bytes.drop 64).isEmpty && decide (c = 0)))

/-- One row of `b3_dk_hash_blocks`, given the specification on shorter inputs. -/
theorem hb_core (key : CV) (kp : SourceValue F) (bytes : List UInt8)
    (ih : ∀ b : List UInt8, b.length < bytes.length → HBSpec key kp b) : HBSpec key kp bytes := by
  intro n c cv layer inp ccp cvp lp r h h' cs hn hk hs hcc hcv hl ev
  have d0 := ObsFn.function_inv (s := source)
    MultiStarkSource.Aggregate.StarkHash.b3_dk_hash_blocks.lookup
    (by simp [MultiStarkSource.Aggregate.StarkHash.b3_dk_hash_blocks, ControlLower.hasControl]) ev
  simp only [MultiStarkSource.Aggregate.StarkHash.b3_dk_hash_blocks] at d0
  obtain ⟨v1, m2, bs3, body4, c5, c6, d7, sel8, d9, rfl⟩ := d0.matchValue_inv
  obtain ⟨vs10, m11, c12, cs13, a14, ev15, rfl⟩ := d7.call_inv
  rw [instanceName_plain_some] at ev15
  obtain ⟨v16, vs17, m18, c19, c20, rfl, d21, a22, rfl⟩ := a14.cons_inv
  obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d21
  obtain ⟨rfl, rfl, rfl⟩ := a22.nil_inv
  obtain ⟨rfl, hsr⟩ := take_block_k hs ev15
  rcases hsr with ⟨hlt, rfl⟩ | ⟨hle, tail, rfl, htail⟩
  · -- fewer than 64 bytes: the byte loop finishes
    rcases selectArm_cons_inv sel8 with ⟨mt24, rfl⟩ | ⟨nm25, -⟩
    swap
    · exact absurd (by rw [Obs.Names.n2864496815413202991])
        (matchPattern_construct_none (by trivial) nm25 [] rfl)
    obtain ⟨vs27, -, -, ml29⟩ := matchPattern_construct_inv mt24
    obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml29
    obtain ⟨vs30, m31, c32, cs33, a34, ev35, rfl⟩ := d9.call_inv
    rw [instanceName_plain_some] at ev35
    obtain ⟨v36, vs43, m44, c45, c46, rfl, d47, a48, rfl⟩ := a34.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d47
    obtain ⟨v37, vs50, m51, c52, c53, rfl, d54, a55, rfl⟩ := a48.cons_inv
    obtain ⟨v56, m57, d58, rfl, hm59⟩ := d54.store_inv
    obtain ⟨vs60, a61, hres62⟩ := d58.construct_inv
    obtain ⟨rfl, rfl, rfl⟩ := a61.nil_inv
    subst hres62
    obtain ⟨v38, vs63, m64, c65, c66, rfl, d67, a68, rfl⟩ := a55.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := d67.literal_inv
    obtain ⟨v39, vs69, m70, c71, c72, rfl, d73, a74, rfl⟩ := a68.cons_inv
    obtain ⟨x75, y76, m77, c78, c79, d80, d81, op82, rfl⟩ := d73.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := d80.literal_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d81
    obtain ⟨v40, vs84, m85, c86, c87, rfl, d88, a89, rfl⟩ := a74.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d88
    obtain ⟨v41, vs91, m92, c93, c94, rfl, d95, a96, rfl⟩ := a89.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d95
    obtain ⟨v42, vs98, m99, c100, c101, rfl, d102, a103, rfl⟩ := a96.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d102
    obtain ⟨rfl, rfl, rfl⟩ := a103.nil_inv
    subst hm59
    obtain rfl := binop_mul op82
    simp only [Obs.Names.n12516105052029042359, type_construct] at ev35
    rw [show (64 : F) * (n : F) = ((64 * n : Nat) : F) by push_cast; ring,
      show (0 : F) = ((0 : Nat) : F) by simp] at ev35
    obtain ⟨ext2, hst⟩ := compress_chunks_spec bytes [] (k := 0) (j := 64 * n) (c := c)
      (cv := cv) (layer := layer) (by omega) (by omega) (by omega) rfl
      (by exact stream_mono (Heap.Extends.snoc _ _) hs) (by exact Leaf.stream_nil_snoc _)
      (by exact loadValue_extend (Heap.Extends.snoc _ _) hcc)
      (by exact loadValue_extend (Heap.Extends.snoc _ _) hcv)
      (by exact hl.mono (Heap.Extends.snoc _ _)) ev35
    refine ⟨(Heap.Extends.snoc _ _).trans ext2, ?_⟩
    rw [hashBlocksK_short key bytes n c cv layer hlt]
    simpa using hst
  · -- a full block
    rcases selectArm_cons_inv sel8 with ⟨mt24, -⟩ | ⟨-, sel26⟩
    · obtain ⟨vs27, hv28, -, -⟩ := matchPattern_construct_inv mt24
      simp at hv28
    rcases selectArm_cons_inv sel26 with ⟨mt107, rfl⟩ | ⟨nm108, -⟩
    swap
    · exact absurd (by rw [Obs.Names.n2864496815413202991])
        (matchPattern_construct_none (by trivial) nm108 [_, _] rfl)
    obtain ⟨vs110, hv111, -, ml112⟩ := matchPattern_construct_inv mt107
    obtain ⟨-, -, rfl⟩ := Value.construct.inj hv111
    obtain ⟨b114, b115, mt116, ml117, rfl⟩ := matchListWith_cons_cons_inv ml112
    obtain rfl := matchPattern_bind_inv mt116
    obtain ⟨b119, b120, mt121, ml122, rfl⟩ := matchListWith_cons_cons_inv ml117
    obtain rfl := matchPattern_bind_inv mt121
    obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml122
    -- `empty`
    obtain ⟨v123, m124, bs125, c126, c127, d128, mt129, d130, rfl⟩ := d9.letValue_inv
    obtain ⟨rfl, rfl⟩ := empty_inv (by rfl) htail d128
    obtain rfl := matchPattern_bind_inv mt129
    -- `at15`
    obtain ⟨v185, m186, bs187, c188, c189, d190, mt191, d192, rfl⟩ := d130.letValue_inv
    obtain ⟨vs193, m194, c195, cs196, a197, ev198, rfl⟩ := d190.call_inv
    rw [instanceName_plain_some] at ev198
    obtain ⟨v199, vs200, m201, c202, c203, rfl, d204, a205, rfl⟩ := a197.cons_inv
    obtain ⟨x206, y207, m208, c209, c210, d211, d212, op213, rfl⟩ := d204.binary_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d211
    obtain ⟨rfl, rfl, rfl⟩ := d212.literal_inv
    obtain ⟨rfl, rfl, rfl⟩ := a205.nil_inv
    obtain rfl := binop_sub op213
    obtain ⟨rfl, rfl⟩ := fields_isZero_k' ev198
    obtain rfl := matchPattern_bind_inv mt191
    -- `start_flag`
    obtain ⟨v215, m216, bs217, c218, c219, d220, mt221, d222, rfl⟩ := d192.letValue_inv
    obtain ⟨vs223, m224, c225, cs226, a227, ev228, rfl⟩ := d220.call_inv
    rw [instanceName_plain_some] at ev228
    obtain ⟨v229, vs230, m231, c232, c233, rfl, d234, a235, rfl⟩ := a227.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d234
    obtain ⟨rfl, rfl, rfl⟩ := a235.nil_inv
    obtain ⟨rfl, rfl⟩ := fields_isZero_k' ev228
    obtain rfl := matchPattern_bind_inv mt221
    -- `end_flag`
    obtain ⟨v237, m238, bs239, c240, c241, d242, mt243, d244, rfl⟩ := d222.letValue_inv
    obtain ⟨x245, y246, m247, c248, c249, d250, d251, op252, rfl⟩ := d242.binary_inv
    obtain ⟨x253, y254, m255, c256, c257, d258, d259, op260, rfl⟩ := d250.binary_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d258
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d259
    obtain ⟨x263, y264, m265, c266, c267, d268, d269, op270, rfl⟩ := d251.binary_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d268
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d269
    obtain rfl := binop_add op260
    obtain rfl := binop_mul op270
    obtain rfl := binop_sub op252
    obtain rfl := matchPattern_bind_inv mt243
    -- `root_flag`
    obtain ⟨v273, m274, bs275, c276, c277, d278, mt279, d280, rfl⟩ := d244.letValue_inv
    obtain ⟨x281, y282, m283, c284, c285, d286, d287, op288, rfl⟩ := d278.binary_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d286
    obtain ⟨vs290, m291, c292, cs293, a294, ev295, rfl⟩ := d287.call_inv
    rw [instanceName_plain_some] at ev295
    obtain ⟨v296, vs297, m298, c299, c300, rfl, d301, a302, rfl⟩ := a294.cons_inv
    obtain ⟨p303, d304, ld305⟩ := d301.load_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d304
    obtain ⟨rfl, rfl, rfl⟩ := a302.nil_inv
    obtain rfl := ok_inj (hcc.symm.trans ld305)
    obtain ⟨rfl, rfl⟩ := u64_isZero_k ev295
    obtain rfl := binop_mul op288
    obtain rfl := matchPattern_bind_inv mt279
    -- `flags`
    obtain ⟨v307, m308, bs309, c310, c311, d312, mt313, d314, rfl⟩ := d280.letValue_inv
    obtain ⟨x315, y316, m317, c318, c319, d320, d321, op322, rfl⟩ := d312.binary_inv
    obtain ⟨x323, y324, m325, c326, c327, d328, d329, op330, rfl⟩ := d320.binary_inv
    obtain ⟨x331, y332, m333, c334, c335, d336, d337, op338, rfl⟩ := d328.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := d336.literal_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d337
    obtain ⟨x341, y342, m343, c344, c345, d346, d347, op348, rfl⟩ := d329.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := d346.literal_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d347
    obtain ⟨x351, y352, m353, c354, c355, d356, d357, op358, rfl⟩ := d321.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := d356.literal_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d357
    obtain rfl := binop_add op338
    obtain rfl := binop_mul op348
    obtain rfl := binop_add op330
    obtain rfl := binop_mul op358
    have hv307 := binop_add op322
    have hfl : v307 = .field (((kFlags (decide (n = 0)) ((bytes.drop 64).isEmpty || decide (n = 15))
        ((bytes.drop 64).isEmpty && decide (c = 0))).toNat : Nat) : F) := by
      rw [hv307, kFlags_field]
      congr 1
      simp only [IxVM.Refinement.Ingress.cast_eq_zero (by omega : n < 1024),
        IxVM.Refinement.Ingress.sub15_eq_zero (by omega : n < 1024)]
      by_cases hn0 : n = 0 <;> by_cases hn15 : n = 15 <;> by_cases he : bytes.drop 64 = [] <;>
        by_cases hc0 : c = 0 <;> simp [hn0, hn15, he, hc0]
    obtain rfl := matchPattern_bind_inv mt313
    -- `digest`
    obtain ⟨v361, m362, bs363, c364, c365, d366, mt367, d368, rfl⟩ := d314.letValue_inv
    obtain ⟨vs369, m370, c371, cs372, a373, ev374, rfl⟩ := d366.call_inv
    rw [instanceName_plain_some] at ev374
    obtain ⟨v375, vs380, m381, c382, c383, rfl, d384, a385, rfl⟩ := a373.cons_inv
    obtain ⟨p386, d387, ld388⟩ := d384.load_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d387
    obtain ⟨v376, vs390, m391, c392, c393, rfl, d394, a395, rfl⟩ := a385.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d394
    obtain ⟨v377, vs397, m398, c399, c400, rfl, d401, a402, rfl⟩ := a395.cons_inv
    obtain ⟨p403, d404, ld405⟩ := d401.load_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d404
    obtain ⟨v378, vs407, m408, c409, c410, rfl, d411, a412, rfl⟩ := a402.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := d411.literal_inv
    obtain ⟨v379, vs413, m414, c415, c416, rfl, d417, a418, rfl⟩ := a412.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d417
    obtain ⟨rfl, rfl, rfl⟩ := a418.nil_inv
    obtain rfl := ok_inj (hcv.symm.trans ld388)
    obtain rfl := ok_inj (hcc.symm.trans ld405)
    obtain rfl := matchPattern_bind_inv mt367
    subst hfl
    rw [show (64 : F) = ((64 : Nat) : F) by simp] at ev374
    obtain ⟨rfl, rfl⟩ := compress_init_k (len := 64) (by norm_num) (kFlags_lt _ _ _) ev374
    -- the `(empty, at15)` match
    obtain ⟨v420, m421, bs422, body423, c424, c425, d426, sel427, d428, rfl⟩ :=
      d368.matchValue_inv
    obtain ⟨vs429, a430, rfl⟩ := d426.tuple_inv
    obtain ⟨v431, vs433, m434, c435, c436, rfl, d437, a438, rfl⟩ := a430.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d437
    obtain ⟨v432, vs440, m441, c442, c443, rfl, d444, a445, rfl⟩ := a438.cons_inv
    obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d444
    obtain ⟨rfl, rfl, rfl⟩ := a445.nil_inv
    by_cases hE : bytes.drop 64 = []
    · -- the last block of the input
      have hlen : bytes.length = 64 := by
        have := congrArg List.length hE
        simp at this
        omega
      rcases selectArm_cons_inv sel427 with ⟨mt447, rfl⟩ | ⟨nm448, -⟩
      swap
      · exact absurd (by simp [hE]) (none_lit1_wild nm448)
      obtain ⟨b451, b452, mt453, ml454, rfl⟩ :=
        matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt447)
      obtain ⟨-, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mt453
      obtain ⟨b456, b457, mt458, ml459, rfl⟩ := matchListWith_cons_cons_inv ml454
      obtain rfl := matchPattern_wildcard_inv mt458
      obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml459
      obtain ⟨v460, m461, d462, rfl, hm463⟩ := d428.store_inv
      obtain ⟨vs465, a466, hres467⟩ := d462.construct_inv
      subst hres467
      obtain ⟨v468, vs470, m471, c472, c473, rfl, d474, a475, rfl⟩ := a466.cons_inv
      obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d474
      obtain ⟨v469, vs477, m478, c479, c480, rfl, d481, a482, rfl⟩ := a475.cons_inv
      obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d481
      obtain ⟨rfl, rfl, rfl⟩ := a482.nil_inv
      subst hm463
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      have hD : blockCV bytes n c cv = compress cv (blockWords bytes) c 64
          (kFlags (decide (n = 0)) true (decide (c = 0))) := by
        simp only [blockCV, hE, List.isEmpty_nil, Bool.true_or, Bool.true_and,
          List.take_of_length_le (show bytes.length ≤ 64 by omega)]
        rfl
      rw [hashBlocksK_last_block key bytes n c cv layer hlen, List.reverse_append,
        List.reverse_singleton, List.singleton_append, ← hD]
      simpa only [instanceName_plain_some, type_construct] using
        stack_push_snoc (cv := blockCV bytes n c cv) hl
    · have hlong : 64 < bytes.length := by
        by_contra hc
        apply hE
        rw [List.drop_eq_nil_iff]
        omega
      have hne1 : (Value.field (if bytes.drop 64 = [] then 1 else 0) : SourceValue F) ≠
          .field 1 := by
        simp [hE]
      rcases selectArm_cons_inv sel427 with ⟨mt447, -⟩ | ⟨-, sel449⟩
      · obtain ⟨b451, b452, mt453, -, -⟩ :=
          matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt447)
        exact absurd (MatchesConst.some_inv (MatchesConst.literal 1) mt453).1 hne1
      by_cases hn15 : n = 15
      · -- a chunk's last block, more input after it: push its value, start the next chunk
        subst hn15
        rcases selectArm_cons_inv sel449 with ⟨mt485, rfl⟩ | ⟨nm486, -⟩
        swap
        · exact absurd (by simp) (none_wild_lit1 nm486)
        obtain ⟨b489, b490, mt491, ml492, rfl⟩ :=
          matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt485)
        obtain rfl := matchPattern_wildcard_inv mt491
        obtain ⟨b493, b494, mt495, ml496, rfl⟩ := matchListWith_cons_cons_inv ml492
        obtain ⟨-, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mt495
        obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml496
        obtain ⟨vs512, m513, c514, cs515, a516, ev517, rfl⟩ := d428.call_inv
        rw [instanceName_plain_some] at ev517
        obtain ⟨v518, vs523, m524, c525, c526, rfl, d527, a528, rfl⟩ := a516.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d527
        obtain ⟨v519, vs530, m531, c532, c533, rfl, d534, a535, rfl⟩ := a528.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d534
        obtain ⟨v520, vs536, m537, c538, c539, rfl, d540, a541, rfl⟩ := a535.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := d540.literal_inv
        obtain ⟨v521, vs542, m543, c544, c545, rfl, d546, a547, rfl⟩ := a541.cons_inv
        obtain ⟨v548, m549, d550, rfl, hm551⟩ := d546.store_inv
        obtain ⟨vs552, m553, c554, cs555, a556, ev557, rfl⟩ := d550.call_inv
        rw [instanceName_plain_some] at ev557
        obtain ⟨v558, vs559, m560, c561, c562, rfl, d563, a564, rfl⟩ := a556.cons_inv
        obtain ⟨p565, d566, ld567⟩ := d563.load_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d566
        obtain ⟨rfl, rfl, rfl⟩ := a564.nil_inv
        obtain rfl := ok_inj (hcc.symm.trans ld567)
        obtain ⟨rfl, rfl⟩ := u64_wrappingSucc_k ev557
        obtain ⟨v568, vs569, m570, c571, c572, rfl, d573, a574, rfl⟩ := a547.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d573
        obtain ⟨v575, vs576, m577, c578, c579, rfl, d580, a581, rfl⟩ := a574.cons_inv
        obtain ⟨v582, m583, d584, rfl, hm585⟩ := d580.store_inv
        obtain ⟨vs586, a587, hres588⟩ := d584.construct_inv
        subst hres588
        obtain ⟨v589, vs590, m591, c592, c593, rfl, d594, a595, rfl⟩ := a587.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d594
        obtain ⟨v596, vs597, m598, c599, c600, rfl, d601, a602, rfl⟩ := a595.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d601
        obtain ⟨rfl, rfl, rfl⟩ := a602.nil_inv
        obtain ⟨rfl, rfl, rfl⟩ := a581.nil_inv
        subst hm551 hm585
        simp only [instanceName_plain_some, type_construct] at ev517
        rw [show (0 : F) = ((0 : Nat) : F) by simp] at ev517
        have IH := @ih (bytes.drop 64) (by rw [List.length_drop]; omega)
        unfold HBSpec at IH
        obtain ⟨ext3, hres⟩ := IH (n := 0) (c := c + 1) (cv := key)
          (layer := layer ++ [blockCV bytes 15 c cv]) (by omega)
          (by exact loadValue_extend ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hk)
          (by exact stream_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) htail)
          (by exact loadValue_extend (Heap.Extends.snoc _ _) (loadValue_snoc _ _))
          (by exact loadValue_extend ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hk)
          (by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact stack_push_snoc (hl.mono (Heap.Extends.snoc _ _)))
          ev517
        refine ⟨((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans ext3, ?_⟩
        have hD : blockCV bytes 15 c cv = compress cv (blockWords (bytes.take 64)) c 64
            (kFlags false true false) := by
          have hne : (bytes.drop 64).isEmpty = false := by simpa using hE
          simp only [blockCV, hne, Bool.false_or, Bool.false_and]
          rfl
        rw [hashBlocksK_chunk_end key bytes c cv layer hlong, ← hD]
        exact hres
      · -- a block inside a chunk, more input after it
        have hne2 : (Value.field (if (n : F) - 15 = 0 then 1 else 0) : SourceValue F) ≠
            .field 1 := by
          simp [IxVM.Refinement.Ingress.sub15_eq_zero (by omega : n < 1024), hn15]
        rcases selectArm_cons_inv sel449 with ⟨mt485, -⟩ | ⟨-, sel487⟩
        · obtain ⟨b489, b490, -, ml492, -⟩ :=
            matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt485)
          obtain ⟨b493, b494, mt495, -, -⟩ := matchListWith_cons_cons_inv ml492
          exact absurd (MatchesConst.some_inv (MatchesConst.literal 1) mt495).1 hne2
        rcases selectArm_cons_inv sel487 with ⟨mt604, rfl⟩ | ⟨-, sel606⟩
        swap
        · exact (selectArm_nil_inv sel606).elim
        obtain ⟨b608, b609, mt610, ml611, rfl⟩ :=
          matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt604)
        obtain rfl := matchPattern_wildcard_inv mt610
        obtain ⟨b612, b613, mt614, ml615, rfl⟩ := matchListWith_cons_cons_inv ml611
        obtain rfl := matchPattern_wildcard_inv mt614
        obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml615
        obtain ⟨vs616, m617, c618, cs619, a620, ev621, rfl⟩ := d428.call_inv
        rw [instanceName_plain_some] at ev621
        obtain ⟨v622, vs627, m628, c629, c630, rfl, d631, a632, rfl⟩ := a620.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d631
        obtain ⟨v623, vs634, m635, c636, c637, rfl, d638, a639, rfl⟩ := a632.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d638
        obtain ⟨v624, vs640, m641, c642, c643, rfl, d644, a645, rfl⟩ := a639.cons_inv
        obtain ⟨x646, y647, m648, c649, c650, d651, d652, op653, rfl⟩ := d644.binary_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d651
        obtain ⟨rfl, rfl, rfl⟩ := d652.literal_inv
        obtain ⟨v654, vs655, m656, c657, c658, rfl, d659, a660, rfl⟩ := a645.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d659
        obtain ⟨v661, vs662, m663, c664, c665, rfl, d666, a667, rfl⟩ := a660.cons_inv
        obtain ⟨v668, m669, d670, rfl, hm671⟩ := d666.store_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d670
        obtain ⟨v672, vs673, m674, c675, c676, rfl, d677, a678, rfl⟩ := a667.cons_inv
        obtain ⟨rfl, rfl⟩ := var_lookup (by rfl) d677
        obtain ⟨rfl, rfl, rfl⟩ := a678.nil_inv
        obtain rfl := binop_add op653
        subst hm671
        rw [show (n : F) + 1 = ((n + 1 : Nat) : F) by push_cast; ring] at ev621
        have IH := @ih (bytes.drop 64) (by rw [List.length_drop]; omega)
        unfold HBSpec at IH
        obtain ⟨ext2, hres⟩ := IH (n := n + 1) (c := c) (cv := blockCV bytes n c cv)
          (layer := layer) (by omega) (by exact loadValue_extend (Heap.Extends.snoc _ _) hk)
          (by exact stream_mono (Heap.Extends.snoc _ _) htail)
          (by exact loadValue_extend (Heap.Extends.snoc _ _) hcc) (by exact loadValue_snoc _ _)
          (by exact hl.mono (Heap.Extends.snoc _ _)) ev621
        refine ⟨(Heap.Extends.snoc _ _).trans ext2, ?_⟩
        have hD : blockCV bytes n c cv = compress cv (blockWords (bytes.take 64)) c 64
            (kFlags (decide (n = 0)) false false) := by
          have hne : (bytes.drop 64).isEmpty = false := by simpa using hE
          simp only [blockCV, hne, Bool.false_or, Bool.false_and, decide_eq_false hn15]
          rfl
        rw [hashBlocksK_step key bytes n c cv layer hlong hn15, ← hD]
        exact hres

theorem hash_blocks_le (key : CV) (kp : SourceValue F) (N : Nat) :
    ∀ bytes : List UInt8, bytes.length ≤ N → HBSpec key kp bytes := by
  induction N with
  | zero =>
    intro bytes hb
    exact hb_core key kp bytes (fun b hlt => absurd hlt (by omega))
  | succ N ih =>
    intro bytes hb
    exact hb_core key kp bytes (fun b hlt => ih b (by omega))

/-- **`StarkHash::b3_dk_hash_blocks(key_cv, input, block_no, chunk_count, cv, layer)`**
computes `hashBlocksK`: a block per row while 64 bytes are left, then the byte loop, pushing
every chunk's chaining value on the layer stack. -/
theorem hash_blocks_spec (key : CV) (bytes : List UInt8) {n : Nat} {c : UInt64} {cv : CV}
    {layer : List CV} {kp inp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hn : n ≤ 15) (hk : loadValue h kp = .ok (vecV key))
    (hs : Leaf.Stream h bytes inp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : ObsFn W "StarkHash::b3_dk_hash_blocks" [kp, inp, .field (n : F), ccp, cvp, lp]
      h r h' cs) :
    Heap.Extends h h' ∧ Stack h' (hashBlocksK key bytes n c cv layer).reverse r :=
  hash_blocks_le key kp bytes.length bytes (Nat.le_refl _) hn hk hs hcc hcv hl ev

/-! ## `StarkHash::b3_dk_hash` -/

/-- **`StarkHash::b3_dk_hash(key_cv, input)`** on a key pointer to `key` and a byte stream
holding `bytes` returns the model `hashModelK key bytes`, in an extension of the heap. -/
theorem hash_obs (key : CV) {bytes : List UInt8} {kp inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hk : loadValue h kp = .ok (vecV key)) (hs : Leaf.Stream h bytes inp)
    (ev : ObsFn W "StarkHash::b3_dk_hash" [kp, inp] h r h' cs) :
    Heap.Extends h h' ∧ r = vecV (hashModelK key bytes) := by
  obtain ⟨cs1, v1, m1, cs2, m2, m3, hm2, hm3, ev1, ev2, -⟩ := Obs.«StarkHash::b3_dk_hash».obs ev
  subst hm2 hm3
  have ext0 : Heap.Extends h (h ++ [.tuple (List.replicate 8 (.field 0))] ++
      [.construct "Blake3::LayerNode" "Nil" []]) :=
    (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)
  have hcc : loadValue (h ++ [.tuple (List.replicate 8 (.field 0))] ++
      [.construct "Blake3::LayerNode" "Nil" []])
      (.ptr (.tuple (List.map Value.type (List.replicate 8 ((.field 0) : SourceValue F))))
        h.length) = .ok (u64v 0) := by
    have e := loadValue_snoc h (.tuple (List.replicate 8 (.field 0)) : SourceValue F)
    rw [IxVM.Refinement.Ingress.type_tuple] at e
    rw [u64v_zero]
    exact loadValue_extend (Heap.Extends.snoc _ _) e
  obtain ⟨ext1, hst⟩ := hash_blocks_spec key bytes (n := 0) (c := 0) (cv := key) (layer := [])
    (by omega) (loadValue_extend ext0 hk) (stream_mono ext0 hs) hcc (loadValue_extend ext0 hk)
    (by exact stack_nil_snoc _) (by simpa only [Nat.cast_zero] using ev1)
  obtain ⟨ext2, rfl⟩ := compress_layer_spec key _ ev2.erase
    (loadValue_extend ext1 (loadValue_extend ext0 hk)) hst
  exact ⟨ext0.trans (ext1.trans ext2), rfl⟩

/-- **`StarkHash::b3_dk_hash` computes keyed BLAKE3**: on a key pointer to `key` and a byte
stream holding fewer than `2^64` bytes, the result is `digestCVWith key 64 bytes`, the root
chaining value of BLAKE3 from the initial chaining value `key` with the flag
`DERIVE_KEY_MATERIAL`, in an extension of the heap. -/
theorem hash_spec {key : CV} {bytes : List UInt8} {kp inp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_dk_hash" [kp, inp] h r h')
    (hk : loadValue h kp = .ok (vecV key)) (hs : Leaf.Stream h bytes inp)
    (native : _root_.Blake3.Pure.NativeInput bytes) :
    Heap.Extends h h' ∧ r = vecV (Ix.Cert.MultiStark.digestCVWith key 64 bytes) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨ext, rfl⟩ := hash_obs key hk hs ob
  exact ⟨ext, by rw [hashModelK_spec key bytes native]⟩

/-- **`StarkHash::b3_dk_hash` computes a `derive_key` domain's hash**: for a domain `d` of
`Cryptix.CertiFRI.P3.Blake3Domain` in `derive_key` material mode, on a key pointer to the domain's
context key and a byte stream holding `bytes`, the bytes of the result are those of CertiFRI's
`d.hash bytes`. -/
theorem hash_domain_spec (d : Cryptix.CertiFRI.P3.Blake3Domain) (hd : d.domainFlags = 64)
    {bytes : ByteArray} {kp inp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_dk_hash" [kp, inp] h r h')
    (hk : loadValue h kp = .ok (vecV (Ix.Cert.MultiStark.digestToCV d.keyWords)))
    (hs : Leaf.Stream h bytes.data.toList inp) (native : bytes.size < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ cv, r = vecV cv ∧
      (d.hash bytes).toBytes = ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray := by
  obtain ⟨ext, rfl⟩ := hash_spec ev hk hs
    (by show bytes.data.toList.length < 2 ^ 64; rw [Array.length_toList]; exact native)
  refine ⟨ext, _, rfl, ?_⟩
  rw [Ix.Cert.MultiStark.blake3Domain_hash_eq_digestWith, hd,
    Ix.Cert.MultiStark.digestWith_eq_cvBytes_digestCVWith]

/-- **The `v6` batch transcript hash**: on a key pointer to the context key of
`derive_key("multi-stark/v6/transcript/batch")`, `StarkHash::b3_dk_hash` computes CertiFRI's
`Blake3Domain.transcriptBatch.hash`. -/
theorem hash_transcriptBatch_spec {bytes : ByteArray} {kp inp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_dk_hash" [kp, inp] h r h')
    (hk : loadValue h kp = .ok
      (vecV (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)))
    (hs : Leaf.Stream h bytes.data.toList inp) (native : bytes.size < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ cv, r = vecV cv ∧
      (Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.hash bytes).toBytes =
        ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray :=
  hash_domain_spec _ (by decide) ev hk hs native

/-! ## The batch transcript's context key -/

theorem u32_fromBytes_k {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_bytes" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨_, ob⟩ := Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u32_fromBytes ob

open Aiur.Library.Blake3 (wordOfBytes) in
theorem transcriptBatchKey_words :
    Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.v6TranscriptBatchKey =
      #v[wordOfBytes 72 85 148 86, wordOfBytes 194 178 174 11, wordOfBytes 221 40 188 176,
        wordOfBytes 153 38 190 158, wordOfBytes 130 79 178 215, wordOfBytes 77 15 71 53,
        wordOfBytes 211 24 95 6, wordOfBytes 79 153 178 243] := by
  decide +kernel

open Aiur.Library.Blake3 (wordOfBytes) in
/-- **`StarkHash::v6_transcript_batch_cv()`** is the context key of
`derive_key("multi-stark/v6/transcript/batch")`, CertiFRI's
`Blake3Domain.transcriptBatch.keyWords`. -/
theorem transcript_batch_cv_spec {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "StarkHash::v6_transcript_batch_cv" [] h r h' cs) :
    r = vecV (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords) ∧
      h' = h := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, m1, cs1, m2, cs2, m3, cs3, m4, cs4, m5, cs5, m6, cs6,
    m7, cs7, m8, cs8, rfl, e1, e2, e3, e4, e5, e6, e7, e8, rfl, -⟩ :=
    Obs.«StarkHash::v6_transcript_batch_cv».obs ev
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e1
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e2
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e3
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e4
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e5
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e6
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e7
  obtain ⟨rfl, rfl⟩ := u32_fromBytes_k e8
  refine ⟨?_, rfl⟩
  show _ = vecV (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.v6TranscriptBatchKey)
  rw [transcriptBatchKey_words]
  have e : (vecV #v[wordOfBytes 72 85 148 86, wordOfBytes 194 178 174 11,
      wordOfBytes 221 40 188 176, wordOfBytes 153 38 190 158, wordOfBytes 130 79 178 215,
      wordOfBytes 77 15 71 53, wordOfBytes 211 24 95 6, wordOfBytes 79 153 178 243] :
      SourceValue F) =
      .tuple [IxVM.Refinement.Ingress.wv (wordOfBytes 72 85 148 86),
        IxVM.Refinement.Ingress.wv (wordOfBytes 194 178 174 11),
        IxVM.Refinement.Ingress.wv (wordOfBytes 221 40 188 176),
        IxVM.Refinement.Ingress.wv (wordOfBytes 153 38 190 158),
        IxVM.Refinement.Ingress.wv (wordOfBytes 130 79 178 215),
        IxVM.Refinement.Ingress.wv (wordOfBytes 77 15 71 53),
        IxVM.Refinement.Ingress.wv (wordOfBytes 211 24 95 6),
        IxVM.Refinement.Ingress.wv (wordOfBytes 79 153 178 243)] := rfl
  rw [e]
  simp only [IxVM.Refinement.Ingress.wv_wordOfBytes, IxVM.Refinement.Ingress.w4_lit]
  simp

end MultiStarkSource.Aggregate.Keyed
