import IxCCAiur.Blake3SpecCore
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for BLAKE3 Chunk & Block Loops (`IxCCAiur.Blake3SpecStreams`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open Internal
open private gByte nilPat consPat blake3FinishArm1 blake3FinishArm2 blake3FinishArm3 from IxCCAiur.Blake3Core

section StreamsLoop

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world) (deps : StreamDeps world)

/-! ### `Blake3::finish`, `Blake3::compress_chunks`, and `Blake3::hash_blocks` -/

private theorem evalExpr_zeroBlock_inv (lib : Blake3LibraryWorld world)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.repeat (.global "UInt32::ZERO" (some (.array .field 4))) 16) h r h') :
    r = vecV (Vector.replicate 16 (0 : UInt32)) ∧ h' = h := by
  obtain ⟨v, evg, rfl⟩ := evalExpr_repeat_inv ev
  cases evg with
  | global hlook hto hb =>
    simp only [Generic.Ty.subst] at hlook
    rw [lib.const_u32_zero] at hlook
    cases hlook
    have hto' : Consts.toExpr (.repeat (.global "UInt8::BYTE_0" (some .field)) 4 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 4) := by
      rw [Consts.toExpr, Consts.toExpr]; rfl
    rw [hto'] at hto
    cases hto
    obtain ⟨b, evb, rfl⟩ := evalExpr_repeat_inv hb
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) evb
    refine ⟨?_, rfl⟩
    rfl


private theorem flags_nat (s e r : Bool) :
    (Aiur.Library.Blake3.blockFlags s e r).toNat =
      (if s then 1 else 0) + 2 * (if e then 1 else 0) + 8 * (if r then 1 else 0) := by
  cases s <;> cases e <;> cases r <;> decide

omit [DecidableEq F] in
private theorem flags_general (s e r : Bool) :
    ((Aiur.Library.Blake3.blockFlags s e r).toNat : F) =
      (if s then 1 else 0) + 2 * (if e then 1 else 0) + 8 * (if r then 1 else 0) := by
  rw [flags_nat]
  cases s <;> cases e <;> cases r <;> norm_num

omit [DecidableEq F] in
private theorem flags_field (s r : Bool) :
    ((Aiur.Library.Blake3.blockFlags s true r).toNat : F) =
      (2 : F) + (if r then 1 else 0) * 8 + (if s then 1 else 0) * 1 := by
  rw [flags_general]
  cases s <;> cases r <;> norm_num

private theorem flags_lt (s e r : Bool) : (Aiur.Library.Blake3.blockFlags s e r).toNat < 256 := by
  cases s <;> cases e <;> cases r <;> decide

private theorem padded_block (acc : List UInt8) (k : Nat) (hacc : acc.length = k) (hk : k ≤ 64) :
    Blake3.Pure.blockWords ((List.replicate (64 - k) 0 ++ acc).take 64).reverse =
      Blake3.Pure.blockWords acc.reverse := by
  have hlen : (List.replicate (64 - k) (0 : UInt8) ++ acc).length = 64 := by simp; omega
  rw [List.take_of_length_le (by omega), List.reverse_append, List.reverse_replicate]
  have h := Aiur.Library.Blake3.bytes_to_block_spec acc.reverse (by simp; omega)
  rwa [List.length_reverse, hacc] at h

include hc lib deps in
/-- **`Blake3::finish`**: finalizes the trailing byte accumulator, pushing the final chunk
chaining value onto the layer stack as modeled by `Aiur.Library.Blake3.finish`. -/
theorem eval_finish_of {acc : List UInt8} {k j : Nat} {c : UInt64} {cv : Blake3.Pure.CV}
    {layer : List Blake3.Pure.CV} {accp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hk : k ≤ 63) (hj : j < 1024) (hkj : k ≤ j) (hacc : acc.length = k)
    (hs : Stream h acc accp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : EvalFn world "Blake3::finish" [accp, .field (k : F), .field (j : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.finish acc k j c cv layer).reverse r := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_finish rfl ev
  obtain ⟨vCS, _, evCS, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evCS
  obtain ⟨vCE, _, evCE, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evCE
  obtain ⟨vRT, _, evRT, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evRT
  obtain ⟨sv, _, bs, armBody, evSc, sel, db⟩ := evalExpr_match_inv k3
  obtain ⟨vk, vj, _, evk, evj, rfl⟩ := evalExpr_tuple2_inv evSc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evj
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero] at sel
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.cast_zero] at sel
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
      · rw [match_tuple2_ll] at mt
        simp only [and_self, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt
        subst mt
        -- Arm 1: k = 0, j = 0 (empty input iff c = 0)
        simp only [List.nil_append, blake3FinishArm1] at db
        obtain ⟨vcc, _, bs1, arm1, evCC, sel1, db1⟩ := evalExpr_match_inv db
        obtain ⟨pcc, evpcc, ldcc⟩ := evalExpr_load_inv evCC
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpcc
        obtain rfl := Except.ok.inj (hcc.symm.trans ldcc)
        rcases selectArm_cons_inv sel1 with ⟨mt1, rfl⟩ | ⟨nm1, sel2⟩
        · rw [deps.match_zeros8_u64v] at mt1
          by_cases hc0 : c = 0
          · subst hc0
            simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt1
            subst mt1
            simp only [List.nil_append] at db1
            obtain ⟨vfl, _, evfl, k4⟩ := evalExpr_let_bind_inv db1
            obtain ⟨vf1, vf2, _, evf1, evf2, opA2⟩ := evalExpr_binary_inv evfl
            obtain ⟨vf3, vf4, _, evf3, evf4, opA1⟩ := evalExpr_binary_inv evf1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evf3
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evf4
            obtain rfl := binop_add opA1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evf2
            obtain rfl := binop_add opA2
            obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv k4
            obtain ⟨vlp, vci, _, evlp, evci, rfl⟩ := evalExpr_construct2_inv evcell
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlp
            obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, eg0, eg1, eg2, eg3, eg4, calCI⟩ :=
              evalExpr_call5_inv evci
            obtain ⟨pg0, epg0, ldg0⟩ := evalExpr_load_inv eg0
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg0
            obtain rfl := Except.ok.inj (hcv.symm.trans ldg0)
            obtain ⟨rfl, rfl⟩ := evalExpr_zeroBlock_inv lib eg1
            obtain ⟨pg2, epg2, ldg2⟩ := evalExpr_load_inv eg2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg2
            obtain rfl := Except.ok.inj (hcc.symm.trans ldg2)
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eg3
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg4
            have hfl : (8 : F) + 1 + 2 = ((Aiur.Library.Blake3.blockFlags true true true).toNat : F) := by
              rw [flags_general]; norm_num
            rw [hfl, show (0 : F) = ((0 : Nat) : F) by simp] at calCI
            obtain ⟨rfl, rfl⟩ := deps.compress_init' (len := 0) (by omega) (flags_lt _ _ _) calCI
            refine ⟨Heap.Extends.snoc _ _, ?_⟩
            rw [type_construct]
            have hmodel : Aiur.Library.Blake3.finish acc 0 0 0 cv layer =
                layer ++ [Blake3.Pure.compress cv (Blake3.Pure.blockWords []) 0 0
                  (Aiur.Library.Blake3.blockFlags true true true)] := by
              simp [Aiur.Library.Blake3.finish]
            rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append,
              Aiur.Library.Blake3.blockWords_nil]
            exact stack_push_snoc hl
          · simp [hc0] at mt1
        · rw [deps.match_zeros8_u64v] at nm1
          have hc0 : c ≠ 0 := fun e => by subst e; simp at nm1
          rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
          · rw [match_wildcard] at mt2
            cases mt2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) db1
            exact ⟨Heap.Extends.refl _, by simpa [Aiur.Library.Blake3.finish, hc0] using hl⟩
          · exact False.elim (selectArm_nil_inv sel3)
      · rw [match_tuple2_ll] at nm; simp at nm
    · -- Arm 2: k = 0, j ≠ 0
      have hjne : (0 : F) ≠ (j : F) := u32Compat_ne_zero hc hj hj0
      rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
      · rw [match_tuple2_ll] at mt; simp [hjne] at mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, _⟩
        · rw [match_tuple2_lw] at mt2
          simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt2
          subst mt2
          simp only [List.nil_append, blake3FinishArm2] at db
          obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv db
          obtain ⟨vlp, vcv, _, evlp, evcv, rfl⟩ := evalExpr_construct2_inv evcell
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlp
          obtain ⟨pcv, evpcv, ldcv⟩ := evalExpr_load_inv evcv
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpcv
          obtain rfl := Except.ok.inj (hcv.symm.trans ldcv)
          refine ⟨Heap.Extends.snoc _ _, ?_⟩
          rw [type_construct]
          have hmodel : Aiur.Library.Blake3.finish acc 0 j c cv layer = layer ++ [cv] := by
            simp [Aiur.Library.Blake3.finish, hj0]
          rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact stack_push_snoc hl
        · rw [match_tuple2_lw] at nm2; simp at nm2
  · -- Arm 3: k ≠ 0 (partial block padded to 64 bytes)
    have hkne : (0 : F) ≠ (k : F) := u32Compat_ne_zero hc (by omega) hk0
    rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
    · rw [match_tuple2_ll] at mt; simp [hkne] at mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, _⟩ | ⟨_, sel3⟩
      · rw [match_tuple2_lw] at mt2; simp [hkne] at mt2
      · rcases selectArm_cons_inv sel3 with ⟨mt3, rfl⟩ | ⟨_, sel4⟩
        · rw [match_tuple2_ww] at mt3
          cases mt3
          simp only [List.nil_append, blake3FinishArm3] at db
          obtain ⟨vfl, _, evfl, k4⟩ := evalExpr_let_bind_inv db
          obtain ⟨vf1, vf2, _, evf1, evf2, opA2⟩ := evalExpr_binary_inv evfl
          obtain ⟨vfce, vfrt, _, evfce, evfrt, opA1⟩ := evalExpr_binary_inv evf1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evfce
          obtain ⟨vciz, vrt, _, evciz, evrt, opM1⟩ := evalExpr_binary_inv evfrt
          obtain ⟨vcc, _, evcc, calCIZ⟩ := evalExpr_call1_inv evciz
          obtain ⟨pcc, epcc, ldcc⟩ := evalExpr_load_inv evcc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epcc
          obtain rfl := Except.ok.inj (hcc.symm.trans ldcc)
          obtain ⟨rfl, rfl⟩ := deps.u64_is_zero calCIZ
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evrt
          obtain rfl := binop_mul opM1
          obtain rfl := binop_add opA1
          obtain ⟨vfiz, vcs, _, evfiz, evcs, opM2⟩ := evalExpr_binary_inv evf2
          obtain ⟨vdiff, _, evdiff, calFIZ⟩ := evalExpr_call1_inv evfiz
          obtain ⟨vj', vk', _, evj', evk', opSub1⟩ := evalExpr_binary_inv evdiff
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evj'
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk'
          obtain rfl := binop_sub opSub1
          rw [show (j : F) - (k : F) = ((j - k : Nat) : F) by
            push_cast [Nat.cast_sub hkj]; ring] at calFIZ
          obtain ⟨rfl, rfl⟩ := deps.fields_is_zero (by omega) calFIZ
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evcs
          obtain rfl := binop_mul opM2
          obtain rfl := binop_add opA2
          obtain ⟨vblk, _, evblk, k5⟩ := evalExpr_let_bind_inv k4
          obtain ⟨vpad, _, evpad, calB2B⟩ := evalExpr_call1_inv evblk
          obtain ⟨vacc, v64k, _, _, evacc, ev64k, calPad⟩ := evalExpr_call2_inv evpad
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evacc
          obtain ⟨v64, vk'', _, ev64, evk'', opSub2⟩ := evalExpr_binary_inv ev64k
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev64
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk''
          obtain rfl := binop_sub opSub2
          rw [show (64 : F) - (k : F) = ((64 - k : Nat) : F) by
            push_cast [Nat.cast_sub (by omega : k ≤ 64)]; ring] at calPad
          obtain ⟨ext1, hpad⟩ := deps.pad_block (64 - k) (by omega) hs calPad
          obtain ⟨rfl, _, rfl⟩ := deps.bytes_to_block hpad calB2B
          obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv k5
          obtain ⟨vlp, vci, _, evlp, evci, rfl⟩ := evalExpr_construct2_inv evcell
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlp
          obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, eg0, eg1, eg2, eg3, eg4, calCI⟩ :=
            evalExpr_call5_inv evci
          obtain ⟨pg0, epg0, ldg0⟩ := evalExpr_load_inv eg0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg0
          obtain rfl := Except.ok.inj ((loadValue_extend ext1 hcv).symm.trans ldg0)
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg1
          obtain ⟨pg2, epg2, ldg2⟩ := evalExpr_load_inv eg2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg2
          obtain rfl := Except.ok.inj ((loadValue_extend ext1 hcc).symm.trans ldg2)
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg4
          have hfl : ((2 : F) + if c = 0 then 8 else 0) + (if j - k = 0 then 1 else 0) =
              ((Aiur.Library.Blake3.blockFlags (decide (j - k = 0)) true (decide (c = 0))).toNat : F) := by
            rw [flags_field]
            by_cases hc0 : c = 0 <;> by_cases hjk : j - k = 0 <;> simp [hc0, hjk]
          rw [hfl] at calCI
          obtain ⟨rfl, rfl⟩ := deps.compress_init' (len := k) (by omega) (flags_lt _ _ _) calCI
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_⟩
          rw [type_construct]
          have hmodel : Aiur.Library.Blake3.finish acc k j c cv layer =
              layer ++ [Blake3.Pure.compress cv (Blake3.Pure.blockWords acc.reverse) c k.toUInt32
                (Aiur.Library.Blake3.blockFlags (decide (j - k = 0)) true (decide (c = 0)))] := by
            simp [Aiur.Library.Blake3.finish, hk0]
          rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append,
            ← padded_block acc k hacc (by omega)]
          exact stack_push_snoc (hl.mono ext1)
        · exact False.elim (selectArm_nil_inv sel4)

include hc lib deps in
/-- **`Blake3::compress_chunks`** on fewer bytes than remain in the current 64-byte block
(the tail reached by `Blake3::hash_blocks`). -/
theorem eval_compress_chunks_of (bytes acc : List UInt8) {k j : Nat} {c : UInt64}
    {cv : Blake3.Pure.CV} {layer : List Blake3.Pure.CV}
    {inp accp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hk : k + bytes.length ≤ 63) (hj : j + bytes.length < 1024) (hkj : k ≤ j)
    (hacc : acc.length = k)
    (hs : Stream h bytes inp) (hsa : Stream h acc accp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : EvalFn world "Blake3::compress_chunks"
      [inp, accp, .field (k : F), .field (j : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧
      Stack h' (Aiur.Library.Blake3.finish (bytes.reverse ++ acc)
        (k + bytes.length) (j + bytes.length) c cv layer).reverse r := by
  induction bytes generalizing acc k j inp accp ccp cvp lp r h h' with
  | nil =>
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_chunks rfl ev
    obtain ⟨v, _, bs, armBody, evLd, sel, db⟩ := evalExpr_match_inv body
    obtain ⟨p, evp, ld⟩ := evalExpr_load_inv evLd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evp
    rcases stream_inv hs ld with ⟨_, rfl⟩ | ⟨_, _, _, he, _, _⟩
    · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
      · rw [nilPat, match_construct0_same _ _ node_ctor] at mt
        cases mt
        simp only [List.nil_append] at db
        obtain ⟨a0, a1, a2, a3, a4, a5, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, calFin⟩ :=
          evalExpr_call6_inv db
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
        simpa using eval_finish_of hc lib deps (by simp at hk; omega) (by simp at hj; omega)
          hkj hacc hsa hcc hcv hl calFin
      · rw [nilPat, match_construct0_same _ _ node_ctor] at nm; cases nm
    · cases he
  | cons x xs ih =>
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_chunks rfl ev
    obtain ⟨v, _, bs, armBody, evLd, sel, db⟩ := evalExpr_match_inv body
    obtain ⟨p, evp, ld⟩ := evalExpr_load_inv evLd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evp
    rcases stream_inv hs ld with ⟨he, _⟩ | ⟨x', xs', tail, he, rfl, htail⟩
    · cases he
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
      · rw [nilPat, match_construct_ne_ctor _ _ (by decide)] at mt; cases mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
        · rw [consPat, match_construct2_bind _ _ node_ctor] at mt2
          cases mt2
          obtain ⟨vacc', _, evSt, k1⟩ := evalExpr_let_bind_inv db
          obtain ⟨vnode, _, evnode, rfl, rfl⟩ := evalExpr_store_inv evSt
          obtain ⟨vh, va, _, evh, eva, rfl⟩ := evalExpr_construct_stream2_inv evnode
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
          obtain ⟨vk', _, evk', hbr⟩ := evalExpr_match_lit_wild_inv k1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk'
          rcases hbr with ⟨heq63, _⟩ | ⟨_, hbW⟩
          · have hk63 : k = 63 := u32Compat_small_inj hc (by simp at hk; omega) (by omega)
              (by rw [Nat.cast_ofNat]; exact Value.field.inj heq63)
            simp at hk; omega
          · obtain ⟨g0, g1, g2, g3, g4, g5, g6, _, _, _, _, _, _, _,
              e0, e1, e2, e3, e4, e5, e6, calRec⟩ := evalExpr_call7_inv hbW
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
            obtain ⟨vk1, v1, _, evk1, ev1, opK⟩ := evalExpr_binary_inv e2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk1
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
            obtain rfl := binop_add opK
            obtain ⟨vj1, v2, _, evj1, ev2, opJ⟩ := evalExpr_binary_inv e3
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evj1
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev2
            obtain rfl := binop_add opJ
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
            rw [show (k : F) + 1 = ((k + 1 : Nat) : F) by push_cast; ring,
              show (j : F) + 1 = ((j + 1 : Nat) : F) by push_cast; ring] at calRec
            obtain ⟨ext2, hst⟩ := ih (x :: acc) (k := k + 1) (j := j + 1)
              (by simp at hk; omega) (by simp at hj; omega) (by omega) (by simp [hacc])
              (htail.mono (Heap.Extends.snoc _ _)) (stream_cons_snoc hsa)
              (loadValue_extend (Heap.Extends.snoc _ _) hcc)
              (loadValue_extend (Heap.Extends.snoc _ _) hcv)
              (hl.mono (Heap.Extends.snoc _ _)) calRec
            refine ⟨(Heap.Extends.snoc _ _).trans ext2, ?_⟩
            have e1 : (x :: xs).reverse ++ acc = xs.reverse ++ x :: acc := by simp
            have e2 : k + (x :: xs).length = k + 1 + xs.length := by simp; omega
            have e3 : j + (x :: xs).length = j + 1 + xs.length := by simp; omega
            rw [e1, e2, e3]
            exact hst
        · exact False.elim (selectArm_nil_inv sel3)

private theorem evalExpr_isEmptyStream_inv {locals : Environment F Nat}
    {ptr : SourceValue F} {bytes : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (hl : locals.find? (·.1 == "rest") = some ("rest", ptr))
    (hs : Stream h bytes ptr)
    (ev : EvalExpr world [] locals
      (.matchValue (.load (.var "rest")) [(nilPat, .literal 1), (.wildcard, .literal 0)]) h r h') :
    r = .field (if bytes = [] then 1 else 0) ∧ h' = h := by
  obtain ⟨v, _, bs, armBody, evLd, sel, db⟩ := evalExpr_match_inv ev
  obtain ⟨p, evp, ld⟩ := evalExpr_load_inv evLd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evp
  rcases stream_inv hs ld with ⟨rfl, rfl⟩ | ⟨x, xs, tail, rfl, rfl, _⟩
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
    · rw [nilPat, match_construct0_same _ _ node_ctor] at mt
      cases mt
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv db
      exact ⟨by simp, rfl⟩
    · rw [nilPat, match_construct0_same _ _ node_ctor] at nm; cases nm
  · rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
    · rw [nilPat, match_construct_ne_ctor _ _ (by decide)] at mt; cases mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
      · rw [match_wildcard] at mt2
        cases mt2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv db
        exact ⟨by simp, rfl⟩
      · exact False.elim (selectArm_nil_inv sel3)

omit [DecidableEq F] in
private theorem sub15_eq_zero (hc : U32.Compatible F) {n : Nat} (hn : n < 1024) :
    ((n : F) - 15 = 0) ↔ n = 15 := by
  rw [sub_eq_zero]
  exact ⟨fun e => u32Compat_small_inj hc hn (by omega) (by simpa using e),
    fun e => by subst e; simp⟩

private def HBSpec (world : World F) (bytes : List UInt8) : Prop :=
  ∀ {n : Nat} {c : UInt64} {cv : Blake3.Pure.CV} {layer : List Blake3.Pure.CV}
    {inp ccp cvp lp r : SourceValue F} {h h' : Heap F},
    n ≤ 15 → Stream h bytes inp → loadValue h ccp = .ok (u64v c) →
    loadValue h cvp = .ok (vecV cv) → Stack h layer.reverse lp →
    EvalFn world "Blake3::hash_blocks" [inp, .field (n : F), ccp, cvp, lp] h r h' →
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.hashBlocks bytes n c cv layer).reverse r

private theorem hb_core (hc : U32.Compatible F) (lib : Blake3LibraryWorld world) (deps : StreamDeps world)
    (bytes : List UInt8) (ih : ∀ b : List UInt8, b.length < bytes.length → HBSpec world b) :
    HBSpec world bytes := by
  intro n c cv layer inp ccp cvp lp r h h' hn hs hcc hcv hl ev
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_hash_blocks rfl ev
  obtain ⟨vtb, _, bs, armBody, evTB, sel, db⟩ := evalExpr_match_inv body
  obtain ⟨vinp, _, evinp, calTB⟩ := evalExpr_call1_inv evTB
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evinp
  obtain ⟨rfl, htb⟩ := deps.take_block hs calTB
  rcases htb with ⟨hlt, rfl⟩ | ⟨hle, tail, rfl, htail⟩
  · -- Short path: fewer than 64 bytes left -> `compress_chunks`
    rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
    · rw [match_construct0_same _ _ blockRead_ctor] at mt
      cases mt
      simp only [List.nil_append] at db
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, _, _, _, _, _, _, _,
          e0, e1, e2, e3, e4, e5, e6, calCC⟩ := evalExpr_call7_inv db
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
      obtain ⟨vnil, _, evnil, rfl, rfl⟩ := evalExpr_store_inv e1
      obtain ⟨rfl, rfl⟩ := evalExpr_construct_stream0_inv evnil
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨v64, vn', _, ev64, evn', opMul⟩ := evalExpr_binary_inv e3
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev64
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn'
      obtain rfl := binop_mul opMul
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
      rw [type_construct, show (0 : F) = ((0 : Nat) : F) by simp,
        show (64 : F) * (n : F) = ((64 * n : Nat) : F) by push_cast; ring] at calCC
      obtain ⟨ext2, hst⟩ := eval_compress_chunks_of hc lib deps bytes [] (k := 0) (j := 64 * n)
        (c := c) (cv := cv) (layer := layer) (by omega) (by omega) (by omega) rfl
        (hs.mono (Heap.Extends.snoc _ _)) (stream_nil_snoc _)
        (loadValue_extend (Heap.Extends.snoc _ _) hcc)
        (loadValue_extend (Heap.Extends.snoc _ _) hcv)
        (hl.mono (Heap.Extends.snoc _ _)) calCC
      refine ⟨(Heap.Extends.snoc _ _).trans ext2, ?_⟩
      rw [Aiur.Library.Blake3.hashBlocks_short bytes n c cv layer hlt,
        Aiur.Library.Blake3.compressChunks_tail c cv layer bytes [] 0 (64 * n) (by omega)]
      exact hst
    · rw [match_construct0_same _ _ blockRead_ctor] at nm
      cases nm
  · -- Full path: ≥ 64 bytes left
    rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
    · rw [match_construct_ne_ctor _ _ (by decide)] at mt; cases mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
      · rw [match_construct2_bind _ _ blockRead_ctor] at mt2
        cases mt2
        obtain ⟨vCS, _, evCS, k1⟩ := evalExpr_let_bind_inv db
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evCS
        obtain ⟨vCE, _, evCE, k2⟩ := evalExpr_let_bind_inv k1
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evCE
        obtain ⟨vRT, _, evRT, k3⟩ := evalExpr_let_bind_inv k2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evRT
        obtain ⟨vEm, _, evEm, k4⟩ := evalExpr_let_bind_inv k3
        obtain ⟨rfl, rfl⟩ := evalExpr_isEmptyStream_inv (by simp) htail evEm
        obtain ⟨vAt, _, evAt, k5⟩ := evalExpr_let_bind_inv k4
        obtain ⟨vSub, _, evSub, calAt⟩ := evalExpr_call1_inv evAt
        obtain ⟨vn1, v15, _, evn1, ev15, opSub⟩ := evalExpr_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn1
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev15
        obtain rfl := binop_sub opSub
        obtain ⟨rfl, rfl⟩ := deps.fields_is_zero_field calAt
        simp only [sub15_eq_zero hc (by omega : n < 1024)] at k5
        obtain ⟨vSt, _, evSt, k6⟩ := evalExpr_let_bind_inv k5
        obtain ⟨vn2, _, evn2, calSt⟩ := evalExpr_call1_inv evSt
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn2
        obtain ⟨rfl, rfl⟩ := deps.fields_is_zero (by omega) calSt
        obtain ⟨vEn, _, evEn, k7⟩ := evalExpr_let_bind_inv k6
        obtain ⟨vea, vem, _, evea, evem, opSubE⟩ := evalExpr_binary_inv evEn
        obtain ⟨ve1, va1, _, eve1, eva1, opAddE⟩ := evalExpr_binary_inv evea
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eve1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva1
        obtain rfl := binop_add opAddE
        obtain ⟨ve2, va2, _, eve2, eva2, opMulE⟩ := evalExpr_binary_inv evem
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eve2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva2
        obtain rfl := binop_mul opMulE
        obtain rfl := binop_sub opSubE
        obtain ⟨vRo, _, evRo, k8⟩ := evalExpr_let_bind_inv k7
        obtain ⟨ve3, vciz, _, eve3, evciz, opMulR⟩ := evalExpr_binary_inv evRo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eve3
        obtain ⟨vcc1, _, evcc1, calCIZ⟩ := evalExpr_call1_inv evciz
        obtain ⟨pcc1, epcc1, ldcc1⟩ := evalExpr_load_inv evcc1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epcc1
        obtain rfl := Except.ok.inj (hcc.symm.trans ldcc1)
        obtain ⟨rfl, rfl⟩ := deps.u64_is_zero calCIZ
        obtain rfl := binop_mul opMulR
        obtain ⟨vFl, _, evFl, k9⟩ := evalExpr_let_bind_inv k8
        obtain ⟨vf12, vf3, _, evf12, evf3, opAddF2⟩ := evalExpr_binary_inv evFl
        obtain ⟨vf1, vf2, _, evf1, evf2, opAddF1⟩ := evalExpr_binary_inv evf12
        obtain ⟨vc1, vs1, _, evc1, evs1, opM1⟩ := evalExpr_binary_inv evf1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evs1
        obtain rfl := binop_mul opM1
        obtain ⟨vc2, ve4, _, evc2, eve4, opM2⟩ := evalExpr_binary_inv evf2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eve4
        obtain rfl := binop_mul opM2
        obtain rfl := binop_add opAddF1
        obtain ⟨vc3, vr1, _, evc3, evr1, opM3⟩ := evalExpr_binary_inv evf3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr1
        obtain rfl := binop_mul opM3
        obtain rfl := binop_add opAddF2
        obtain ⟨vDig, _, evDig, k10⟩ := evalExpr_let_bind_inv k9
        obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, eg0, eg1, eg2, eg3, eg4, calCI⟩ :=
          evalExpr_call5_inv evDig
        obtain ⟨pg0, epg0, ldg0⟩ := evalExpr_load_inv eg0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg0
        obtain rfl := Except.ok.inj (hcv.symm.trans ldg0)
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg1
        obtain ⟨pg2, epg2, ldg2⟩ := evalExpr_load_inv eg2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epg2
        obtain rfl := Except.ok.inj (hcc.symm.trans ldg2)
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eg3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eg4
        set bEmpty : Bool := decide (bytes.length ≤ 64)
        have hFlEq : ((if n = 0 then (1 : F) else 0) +
            2 * (((if bytes.length ≤ 64 then 1 else 0) + if n = 15 then 1 else 0) -
                  if n = 15 then if bytes.length ≤ 64 then 1 else 0 else 0) +
            if c = 0 then if bytes.length ≤ 64 then 8 else 0 else 0) =
            ((Aiur.Library.Blake3.blockFlags (decide (n = 0)) (bEmpty || decide (n = 15))
               (bEmpty && decide (c = 0))).toNat : F) := by
          rw [flags_general]
          by_cases hle64 : bytes.length ≤ 64 <;> by_cases hn0 : n = 0 <;>
            by_cases hn15 : n = 15 <;> by_cases hc0 : c = 0 <;>
            simp [bEmpty, hle64, hn0, hn15, hc0]
        rw [hFlEq, show (64 : F) = ((64 : Nat) : F) by simp] at calCI
        obtain ⟨rfl, rfl⟩ := deps.compress_init' (len := 64) (by omega) (flags_lt _ _ _) calCI
        set dig := Blake3.Pure.compress cv (Blake3.Pure.blockWords (bytes.take 64)) c (Nat.toUInt32 64)
          (Aiur.Library.Blake3.blockFlags (decide (n = 0)) (bEmpty || decide (n = 15))
            (bEmpty && decide (c = 0)))
        -- Now match (empty, at15)
        obtain ⟨vsc, _, bsc, armC, evSc, selC, dbC⟩ := evalExpr_match_inv k10
        obtain ⟨vem', vat', _, evem', evat', rfl⟩ := evalExpr_tuple2_inv evSc
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evem'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evat'
        by_cases hempty : bytes.length ≤ 64
        · -- Sub-arm 1: last block (bytes.length = 64)
          have hlen : bytes.length = 64 := by omega
          have hbE : bEmpty = true := by simp [bEmpty, hempty]
          simp only [hempty, ↓reduceIte] at selC
          rcases selectArm_cons_inv selC with ⟨mtc, rfl⟩ | ⟨nmc, _⟩
          · rw [match_tuple2_lw] at mtc
            simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at mtc
            subst mtc
            simp only [List.nil_append] at dbC
            obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv dbC
            obtain ⟨vlp, vdg, _, evlp, evdg, rfl⟩ := evalExpr_construct2_inv evcell
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlp
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evdg
            refine ⟨Heap.Extends.snoc _ _, ?_⟩
            rw [type_construct, Aiur.Library.Blake3.hashBlocks_last_block bytes n c cv layer hlen,
              List.reverse_append, List.reverse_singleton, List.singleton_append]
            have hdigEq : dig = Blake3.Pure.compress cv (Blake3.Pure.blockWords bytes) c
                64 (Aiur.Library.Blake3.blockFlags (decide (n = 0)) true (decide (c = 0))) := by
              simp only [dig, hbE, Bool.true_or, Bool.true_and,
                List.take_of_length_le (by omega : bytes.length ≤ 64)]
              rfl
            rw [← hdigEq]
            exact stack_push_snoc hl
          · rw [match_tuple2_lw] at nmc; simp at nmc
        · -- More bytes remain: 64 < bytes.length
          have hlong : 64 < bytes.length := by omega
          have hbE : bEmpty = false := by simp [bEmpty, hempty]
          simp only [hempty, ↓reduceIte] at selC
          have h10 : (1 : F) ≠ 0 := one_ne_zero
          rcases selectArm_cons_inv selC with ⟨mtc, _⟩ | ⟨_, selC2⟩
          · rw [match_tuple2_lw] at mtc; simp [h10] at mtc
          · by_cases hn15 : n = 15
            · -- Sub-arm 2: chunk end (n = 15)
              simp only [hn15, ↓reduceIte] at selC2
              rcases selectArm_cons_inv selC2 with ⟨mtc2, rfl⟩ | ⟨nmc2, _⟩
              · rw [match_tuple2_wl] at mtc2
                simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at mtc2
                subst mtc2
                simp only [List.nil_append] at dbC
                obtain ⟨viv, _, eviv, k11⟩ := evalExpr_let_bind_inv dbC
                obtain ⟨rfl, rfl⟩ := deps.iv (evalExpr_call0_inv eviv)
                obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, e0, e1, e2, e3, e4, calRec⟩ :=
                  evalExpr_call5_inv k11
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
                obtain ⟨vsucc, _, evsucc, rfl, rfl⟩ := evalExpr_store_inv e2
                obtain ⟨vcc2, _, evcc2, calSucc⟩ := evalExpr_call1_inv evsucc
                obtain ⟨pcc2, epcc2, ldcc2⟩ := evalExpr_load_inv evcc2
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epcc2
                obtain rfl := Except.ok.inj (hcc.symm.trans ldcc2)
                obtain ⟨rfl, rfl⟩ := deps.u64_wrapping_succ calSucc
                obtain ⟨viv', _, eviv', rfl, rfl⟩ := evalExpr_store_inv e3
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eviv'
                obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv e4
                obtain ⟨vlp, vdg, _, evlp, evdg, rfl⟩ := evalExpr_construct2_inv evcell
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlp
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evdg
                rw [type_construct, show (0 : F) = ((0 : Nat) : F) by simp] at calRec
                have hdigEq : dig = Blake3.Pure.compress cv (Blake3.Pure.blockWords (bytes.take 64)) c
                    (Nat.toUInt32 64) (Aiur.Library.Blake3.blockFlags false true false) := by
                  simp [dig, hbE, hn15]
                rw [hdigEq] at calRec
                obtain ⟨ext2, hres⟩ := ih (bytes.drop 64) (by rw [List.length_drop]; omega)
                  (n := 0) (c := c + 1) (cv := Blake3.Pure.iv)
                  (layer := layer ++ [Blake3.Pure.compress cv (Blake3.Pure.blockWords (bytes.take 64)) c
                    (Nat.toUInt32 64) (Aiur.Library.Blake3.blockFlags false true false)])
                  (by omega)
                  (htail.mono (extends3 _ _ _ _))
                  (loadValue_extend ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))
                    (loadValue_snoc _ _))
                  (loadValue_extend (Heap.Extends.snoc _ _) (loadValue_snoc _ _))
                  (by
                    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
                    exact stack_push_snoc
                      (hl.mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))))
                  calRec
                refine ⟨(extends3 _ _ _ _).trans ext2, ?_⟩
                subst hn15
                rw [Aiur.Library.Blake3.hashBlocks_chunk_end bytes c cv layer hlong]
                exact hres
              · rw [match_tuple2_wl] at nmc2; simp at nmc2
            · -- Sub-arm 3: interior block of a chunk (n ≠ 15)
              simp only [hn15, ↓reduceIte] at selC2
              rcases selectArm_cons_inv selC2 with ⟨mtc2, _⟩ | ⟨_, selC3⟩
              · rw [match_tuple2_wl] at mtc2; simp [h10] at mtc2
              · rcases selectArm_cons_inv selC3 with ⟨mtc3, rfl⟩ | ⟨_, selC4⟩
                · rw [match_tuple2_ww] at mtc3
                  cases mtc3
                  simp only [List.nil_append] at dbC
                  obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, e0, e1, e2, e3, e4, calRec⟩ :=
                    evalExpr_call5_inv dbC
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
                  obtain ⟨vn', v1, _, evn', ev1, opAdd⟩ := evalExpr_binary_inv e1
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn'
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
                  obtain rfl := binop_add opAdd
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
                  obtain ⟨vdg, _, evdg, rfl, rfl⟩ := evalExpr_store_inv e3
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evdg
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
                  have hdigEq : dig = Blake3.Pure.compress cv (Blake3.Pure.blockWords (bytes.take 64)) c
                      (Nat.toUInt32 64) (Aiur.Library.Blake3.blockFlags (decide (n = 0)) false false) := by
                    simp [dig, hbE, hn15]
                  rw [hdigEq, show (n : F) + 1 = ((n + 1 : Nat) : F) by push_cast; ring] at calRec
                  obtain ⟨ext2, hres⟩ := ih (bytes.drop 64) (by rw [List.length_drop]; omega)
                    (n := n + 1) (c := c)
                    (cv := Blake3.Pure.compress cv (Blake3.Pure.blockWords (bytes.take 64)) c
                      (Nat.toUInt32 64) (Aiur.Library.Blake3.blockFlags (decide (n = 0)) false false))
                    (layer := layer) (by omega)
                    (htail.mono (Heap.Extends.snoc _ _))
                    (loadValue_extend (Heap.Extends.snoc _ _) hcc)
                    (loadValue_snoc _ _)
                    (hl.mono (Heap.Extends.snoc _ _))
                    calRec
                  refine ⟨(Heap.Extends.snoc _ _).trans ext2, ?_⟩
                  rw [Aiur.Library.Blake3.hashBlocks_step bytes n c cv layer hlong hn15]
                  exact hres
                · exact False.elim (selectArm_nil_inv selC4)
      · exact False.elim (selectArm_nil_inv sel3)

private theorem eval_hash_blocks_le (hc : U32.Compatible F) (lib : Blake3LibraryWorld world) (deps : StreamDeps world) :
    ∀ (N : Nat) (bytes : List UInt8), bytes.length ≤ N → HBSpec world bytes
  | 0, bytes, h => hb_core hc lib deps bytes (fun _ hlt => absurd hlt (by omega))
  | N + 1, bytes, h => hb_core hc lib deps bytes (fun b hlt => eval_hash_blocks_le hc lib deps N b (by omega))

include hc lib deps in
/-- **`Blake3::hash_blocks`**: processes 64-byte blocks and finishes the trailing chunk, pushing
every chunk chaining value onto the layer stack as modeled by `Aiur.Library.Blake3.hashBlocks`. -/
theorem eval_hash_blocks_of (bytes : List UInt8) {n : Nat} {c : UInt64} {cv : Blake3.Pure.CV}
    {layer : List Blake3.Pure.CV} {inp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hn : n ≤ 15) (hs : Stream h bytes inp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : EvalFn world "Blake3::hash_blocks" [inp, .field (n : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.hashBlocks bytes n c cv layer).reverse r :=
  eval_hash_blocks_le hc lib deps bytes.length bytes (Nat.le_refl _) hn hs hcc hcv hl ev


end StreamsLoop

end IxCC.AiurBackend.Blake3Spec
