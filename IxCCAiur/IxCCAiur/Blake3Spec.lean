import IxCCAiur.Blake3SpecCompress
import IxCCAiur.Blake3SpecBlocks
import IxCCAiur.Blake3SpecStreams
import IxCCAiur.Blake3SpecMerkle

/-! # Operational `EvalFn` Contracts for `Aiur.Library.Blake3` (`IxCCAiur.Blake3Spec`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open Internal

section JoinedContracts

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

include hc lib in
private theorem mkStreamDeps : StreamDeps world where
  iv := eval_iv lib
  compress_init' := eval_compress_init' hc lib
  fields_is_zero_field := eval_fields_is_zero_field lib
  fields_is_zero := eval_fields_is_zero hc lib
  match_zeros8_u64v := match_zeros8_u64v hc lib
  u64_is_zero := eval_u64_is_zero hc lib
  u64_wrapping_succ := eval_u64_wrapping_succ hc lib
  take_block := eval_take_block lib
  bytes_to_block := eval_bytes_to_block lib
  pad_block := eval_pad_block hc lib

include hc lib in
private theorem mkMerkleDeps : MerkleDeps world where
  iv := eval_iv lib
  compress_init' := eval_compress_init' hc lib

include hc lib in
/-- **`Blake3::finish`**: finalizes the trailing byte accumulator, pushing the final chunk
chaining value onto the layer stack as modeled by `Aiur.Library.Blake3.finish`. -/
theorem eval_finish {acc : List UInt8} {k j : Nat} {c : UInt64} {cv : Blake3.Pure.CV}
    {layer : List Blake3.Pure.CV} {accp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hk : k ≤ 63) (hj : j < 1024) (hkj : k ≤ j) (hacc : acc.length = k)
    (hs : Stream h acc accp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : EvalFn world "Blake3::finish" [accp, .field (k : F), .field (j : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.finish acc k j c cv layer).reverse r :=
  eval_finish_of hc lib (mkStreamDeps hc lib) hk hj hkj hacc hs hcc hcv hl ev

include hc lib in
/-- **`Blake3::compress_chunks`** on fewer bytes than remain in the current 64-byte block
(the tail reached by `Blake3::hash_blocks`). -/
theorem eval_compress_chunks (bytes acc : List UInt8) {k j : Nat} {c : UInt64}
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
        (k + bytes.length) (j + bytes.length) c cv layer).reverse r :=
  eval_compress_chunks_of hc lib (mkStreamDeps hc lib) bytes acc hk hj hkj hacc hs hsa hcc hcv hl ev

include hc lib in
/-- **`Blake3::hash_blocks`**: processes 64-byte blocks and finishes the trailing chunk, pushing
every chunk chaining value onto the layer stack as modeled by `Aiur.Library.Blake3.hashBlocks`. -/
theorem eval_hash_blocks (bytes : List UInt8) {n : Nat} {c : UInt64} {cv : Blake3.Pure.CV}
    {layer : List Blake3.Pure.CV} {inp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hn : n ≤ 15) (hs : Stream h bytes inp) (hcc : loadValue h ccp = .ok (u64v c))
    (hcv : loadValue h cvp = .ok (vecV cv)) (hl : Stack h layer.reverse lp)
    (ev : EvalFn world "Blake3::hash_blocks" [inp, .field (n : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.hashBlocks bytes n c cv layer).reverse r :=
  eval_hash_blocks_of hc lib (mkStreamDeps hc lib) bytes hn hs hcc hcv hl ev

include hc lib in
/-- **`Blake3::next_layer`**: pairs adjacent chaining values on the layer stack into parent nodes
as modeled by `nlM`. -/
theorem eval_next_layer (st : List Blake3.Pure.CV) {d : Blake3.Pure.CV} {root : Bool}
    {p r : SourceValue F} {h h' : Heap F} (hs : Stack h st p)
    (ev : EvalFn world "Blake3::next_layer" [p, vecV d, .field (rootF root)] h r h') :
    Heap.Extends h h' ∧ ∃ q, r = .tuple [maybeV (nlM root st d).1, q] ∧
      Stack h' (nlM root st d).2 q :=
  eval_next_layer_of lib (mkMerkleDeps hc lib) st hs ev

include hc lib in
/-- **`Blake3::compress_layer`**: reduces a layer stack to its root chaining value as modeled by
`Aiur.Library.Blake3.compressLayer`. -/
theorem eval_compress_layer (st : List Blake3.Pure.CV) {p r : SourceValue F} {h h' : Heap F}
    (hs : Stack h st p) (ev : EvalFn world "Blake3::compress_layer" [p] h r h') :
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.compressLayer st.reverse) :=
  eval_compress_layer_of lib (mkMerkleDeps hc lib) st hs ev

/-! ### `Blake3::hash` -/

include hc lib in
/-- **`Blake3::hash`**: hashes any heap-allocated byte stream to `Aiur.Library.Blake3.hashModel`. -/
theorem eval_hash {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : Stream h bytes inp) (ev : EvalFn world "Blake3::hash" [inp] h r h') :
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.hashModel bytes) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_hash rfl ev
  obtain ⟨viv, _, eviv, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := eval_iv lib (evalExpr_call0_inv eviv)
  obtain ⟨vlay, _, evlay, calCL⟩ := evalExpr_call1_inv k1
  obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, e0, e1, e2, e3, e4, calHB⟩ :=
    evalExpr_call5_inv evlay
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
  obtain ⟨vcc, _, evcc, rfl, rfl⟩ := evalExpr_store_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_zeroU64_inv lib evcc
  obtain ⟨viv', _, eviv', rfl, rfl⟩ := evalExpr_store_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eviv'
  obtain ⟨vnil, _, evnil, rfl, rfl⟩ := evalExpr_store_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv evnil
  rw [type_construct, show (0 : F) = ((0 : Nat) : F) by simp] at calHB
  obtain ⟨ext1, hst⟩ := eval_hash_blocks hc lib bytes (n := 0) (c := 0) (cv := Blake3.Pure.iv)
    (layer := []) (by omega)
    (hs.mono (extends3 _ _ _ _))
    (loadValue_extend ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) (loadValue_snoc _ _))
    (loadValue_extend (Heap.Extends.snoc _ _) (loadValue_snoc _ _))
    (stack_nil_snoc _)
    calHB
  obtain ⟨ext2, rfl⟩ := eval_compress_layer hc lib _ hst calCL
  refine ⟨(extends3 _ _ _ _).trans (ext1.trans ext2), ?_⟩
  rw [List.reverse_reverse]
  rfl

include hc lib in
/-- **`Blake3::hash` computes BLAKE3**: on any native input (`bytes.length < 2^64`), the bytes
of `Blake3::hash`'s returned chaining value equal `Blake3.Pure.digest bytes`. -/
theorem eval_hash_digest {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : Stream h bytes inp) (native : Blake3.Pure.NativeInput bytes)
    (ev : EvalFn world "Blake3::hash" [inp] h r h') :
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.hashModel bytes) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes :=
  ⟨(eval_hash hc lib hs ev).1, (eval_hash hc lib hs ev).2,
    Aiur.Library.Blake3.hash_model_spec bytes native⟩


include hc lib in
/-- **`Blake3::verify_bytes_against` (model level)**: asserts that the 32 entries of `expected`
equal the bytes of `Aiur.Library.Blake3.hashModel bytes`, returning unit. -/
theorem eval_verify_bytes_against_model {bytes : List UInt8} {inp expected r : SourceValue F}
    {h h' : Heap F} (hs : Stream h bytes inp)
    (ev : EvalFn world "Blake3::verify_bytes_against" [inp, expected] h r h') :
    Heap.Extends h h' ∧ r = .tuple [] ∧
      ∀ i (hi : i < 32),
        projectValue expected i = .ok (bv (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes))[i]) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_verify_bytes_against rfl ev
  obtain ⟨vh, _, evh, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨vinp, _, evinp, calHash⟩ := evalExpr_call1_inv evh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evinp
  obtain ⟨ext1, rfl⟩ := eval_hash hc lib hs calHash
  obtain ⟨_, _, evAss, k2⟩ := evalExpr_let_wildcard_inv k1
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vdb, _, evdb, calAF1⟩ := evalExpr_call1_inv evl
  obtain ⟨vh', _, evh', calDB⟩ := evalExpr_call1_inv evdb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh'
  obtain ⟨rfl, rfl⟩ := eval_digest_bytes lib calDB
  obtain ⟨rfl, l1, hl1len, rfl, hl1⟩ := eval_address_to_fields lib calAF1
  obtain ⟨vexp, _, evexp, calAF2⟩ := evalExpr_call1_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evexp
  obtain ⟨rfl, l2, hl2len, rfl, hl2⟩ := eval_address_to_fields lib calAF2
  have hlEq : l1 = l2 := Value.tuple.inj heq
  subst hlEq
  cases k2 with
  | tuple hargs =>
    cases hargs
    refine ⟨ext1, rfl, ?_⟩
    intro i hi
    rw [hl2 i hi, ← hl1 i hi, proj_digestV _ i hi]

omit [DecidableEq F] in
private theorem digest_eq_of_proj (hc : U32.Compatible F) {addr d : Blake3.Pure.Digest}
    {expected : SourceValue F} (ha : expected = digestV addr)
    (hp : ∀ i (hi : i < 32), projectValue expected i = .ok (bv d[i])) : d = addr := by
  subst ha
  apply Vector.ext
  intro i hi
  exact (bv_inj hc (Except.ok.inj ((proj_digestV addr i hi).symm.trans (hp i hi)))).symm

include hc lib in
/-- **`Blake3::verify_bytes_against`**: on any native input (`bytes.length < 2^64`) and
represented address `expected` (`Aiur.Library.Bytes.RepAddress h addr expected`), an accepting
derivation proves `Blake3.Pure.digest bytes = addr`. -/
theorem eval_verify_bytes_against {bytes : List UInt8} {addr : Blake3.Pure.Digest}
    {inp expected r : SourceValue F} {h h' : Heap F}
    (hs : Stream h bytes inp) (ha : Aiur.Library.Bytes.RepAddress h addr expected)
    (native : Blake3.Pure.NativeInput bytes)
    (ev : EvalFn world "Blake3::verify_bytes_against" [inp, expected] h r h') :
    Heap.Extends h h' ∧ r = .tuple [] ∧ Blake3.Pure.digest bytes = addr := by
  obtain ⟨ext, rfl, hproj⟩ := eval_verify_bytes_against_model hc lib hs ev
  refine ⟨ext, rfl, ?_⟩
  rw [← Aiur.Library.Blake3.hash_model_spec bytes native]
  exact digest_eq_of_proj hc ha hproj

include hc lib in
/-- **`Blake3::bytes_to_addr`**: hashes `bytes` and stores its 32-byte digest
`cvBytes (hashModel bytes)` on the heap, returning a pointer to it. -/
theorem eval_bytes_to_addr {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : Stream h bytes inp) (ev : EvalFn world "Blake3::bytes_to_addr" [inp] h r h') :
    Heap.Extends h h' ∧
      loadValue h' r = .ok (digestV (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes))) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_bytes_to_addr rfl ev
  obtain ⟨vh, _, evh, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨vinp, _, evinp, calHash⟩ := evalExpr_call1_inv evh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evinp
  obtain ⟨ext1, rfl⟩ := eval_hash hc lib hs calHash
  obtain ⟨vdb, _, evdb, rfl, rfl⟩ := evalExpr_store_inv k1
  obtain ⟨vh', _, evh', calDB⟩ := evalExpr_call1_inv evdb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh'
  obtain ⟨rfl, rfl⟩ := eval_digest_bytes lib calDB
  exact ⟨ext1.trans (Heap.Extends.snoc _ _), loadValue_snoc _ _⟩

include hc lib in
/-- **`Blake3::bytes_to_addr` on a native input**: stores `Blake3.Pure.digest bytes` on the heap
and returns a pointer to it. -/
theorem eval_bytes_to_addr_digest {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : Stream h bytes inp) (native : Blake3.Pure.NativeInput bytes)
    (ev : EvalFn world "Blake3::bytes_to_addr" [inp] h r h') :
    Heap.Extends h h' ∧ loadValue h' r = .ok (digestV (Blake3.Pure.digest bytes)) := by
  obtain ⟨ext, hld⟩ := eval_bytes_to_addr hc lib hs ev
  rw [Aiur.Library.Blake3.hash_model_spec bytes native] at hld
  exact ⟨ext, hld⟩


end JoinedContracts

/-! ## Section 8: Bundled `Blake3Contracts`, Field Instantiations, and Smoke Verification -/

section BundledContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- **Tier-1 certified operational `EvalFn` contract bundle for `Aiur.Library.Blake3`**.

Any compiler pass or program-refinement proof in `IxCCAiur` that calls `Aiur.Library.Blake3`
functions can depend solely on `Blake3Contracts world` (obtained directly from the computable
checker `checkBlake3World s = true` plus `U32.Compatible F`), without ever importing `IxVM` or
`IxVMRefinement`. -/
structure Blake3Contracts (world : World F) : Prop where
  iv : ∀ {r h h'}, EvalFn world "Blake3::iv" [] h r h' →
    r = vecV Blake3.Pure.iv ∧ h' = h
  g_function : ∀ {a b c d x y : UInt32} {r h h'},
    EvalFn world "Blake3::g_function" [wv a, wv b, wv c, wv d, wv x, wv y] h r h' →
    r = vecV (Blake3.Pure.mix a b c d x y) ∧ h' = h
  compress_inner_j : ∀ {s m : Blake3.Pure.Block} {r h h'},
    EvalFn world "Blake3::compress_inner_j" [stateV s m] h r h' →
    r = stateV (Aiur.Library.Blake3.compressInnerJ s m) m ∧ h' = h
  compress : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat}, len < 256 → fl < 256 → ∀ {r h h'},
    EvalFn world "Blake3::compress"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h
  compress_init : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat}, len < 256 → fl < 256 → ∀ {r h h'},
    EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h
  compress_init' : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len : Nat} {fl : UInt32}, len < 256 → fl.toNat < 256 → ∀ {r h h'},
    EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl) ∧ h' = h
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
  hash_blocks : ∀ (bytes : List UInt8) {n : Nat} {c : UInt64} {cv : Blake3.Pure.CV}
    {layer : List Blake3.Pure.CV} {inp ccp cvp lp r : SourceValue F} {h h' : Heap F},
    n ≤ 15 → Stream h bytes inp → loadValue h ccp = .ok (u64v c) →
    loadValue h cvp = .ok (vecV cv) → Stack h layer.reverse lp →
    EvalFn world "Blake3::hash_blocks" [inp, .field (n : F), ccp, cvp, lp] h r h' →
    Heap.Extends h h' ∧ Stack h' (Aiur.Library.Blake3.hashBlocks bytes n c cv layer).reverse r
  next_layer : ∀ (st : List Blake3.Pure.CV) {d : Blake3.Pure.CV} {root : Bool}
    {p r : SourceValue F} {h h' : Heap F},
    Stack h st p → EvalFn world "Blake3::next_layer" [p, vecV d, .field (rootF root)] h r h' →
    Heap.Extends h h' ∧ ∃ q, r = .tuple [maybeV (nlM root st d).1, q] ∧
      Stack h' (nlM root st d).2 q
  compress_layer : ∀ (st : List Blake3.Pure.CV) {p r : SourceValue F} {h h' : Heap F},
    Stack h st p → EvalFn world "Blake3::compress_layer" [p] h r h' →
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.compressLayer st.reverse)
  hash : ∀ {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F},
    Stream h bytes inp → EvalFn world "Blake3::hash" [inp] h r h' →
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.hashModel bytes)
  hash_digest : ∀ {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F},
    Stream h bytes inp → Blake3.Pure.NativeInput bytes →
    EvalFn world "Blake3::hash" [inp] h r h' →
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.hashModel bytes) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes
  digest_bytes : ∀ {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::digest_bytes" [vecV cv] h r h' →
    r = digestV (Blake3.Pure.cvBytes cv) ∧ h' = h
  address_to_fields : ∀ {x r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::address_to_fields" [x] h r h' →
    h' = h ∧ ∃ (l : List (SourceValue F)) (hl : l.length = 32), r = .tuple l ∧
      ∀ i (hi : i < 32), projectValue x i = .ok (l[i]'(hl ▸ hi))
  address_to_fields_digestV : ∀ {addr : Blake3.Pure.Digest} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::address_to_fields" [digestV addr] h r h' →
    r = .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field) ∧ h' = h
  address_from_fields : ∀ {raw r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::address_from_fields" [raw] h r h' →
    ∃ d : Blake3.Pure.Digest, r = digestV d ∧
      (∀ i (hi : i < 32), projectValue raw i = .ok (bv d[i])) ∧ h' = h
  verify_bytes_against_model : ∀ {bytes : List UInt8} {inp expected r : SourceValue F}
    {h h' : Heap F}, Stream h bytes inp →
    EvalFn world "Blake3::verify_bytes_against" [inp, expected] h r h' →
    Heap.Extends h h' ∧ r = .tuple [] ∧
      ∀ i (hi : i < 32),
        projectValue expected i = .ok (bv (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes))[i])
  verify_bytes_against : ∀ {bytes : List UInt8} {addr : Blake3.Pure.Digest}
    {inp expected r : SourceValue F} {h h' : Heap F},
    Stream h bytes inp → Aiur.Library.Bytes.RepAddress h addr expected →
    Blake3.Pure.NativeInput bytes →
    EvalFn world "Blake3::verify_bytes_against" [inp, expected] h r h' →
    Heap.Extends h h' ∧ r = .tuple [] ∧ Blake3.Pure.digest bytes = addr
  bytes_to_addr : ∀ {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F},
    Stream h bytes inp → EvalFn world "Blake3::bytes_to_addr" [inp] h r h' →
    Heap.Extends h h' ∧
      loadValue h' r = .ok (digestV (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)))
  bytes_to_addr_digest : ∀ {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F},
    Stream h bytes inp → Blake3.Pure.NativeInput bytes →
    EvalFn world "Blake3::bytes_to_addr" [inp] h r h' →
    Heap.Extends h h' ∧ loadValue h' r = .ok (digestV (Blake3.Pure.digest bytes))
  pack_word : ∀ {w : UInt32} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::pack_word" [wv w] h r h' →
    r = .field (w.toNat : F) ∧ h' = h
  pack_digest : ∀ {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::pack_digest" [vecV cv] h r h' →
    r = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) ∧ h' = h

/-- Construct `Blake3Contracts world` from `U32.Compatible F` and `Blake3LibraryWorld world`. -/
theorem Blake3Contracts.ofLibraryWorld {world : World F}
    (hc : U32.Compatible F) (lib : Blake3LibraryWorld world) : Blake3Contracts world where
  iv := eval_iv lib
  g_function := eval_g_function hc lib
  compress_inner_j := eval_compress_inner_j hc lib
  compress := eval_compress hc lib
  compress_init := eval_compress_init hc lib
  compress_init' := eval_compress_init' hc lib
  take_block := eval_take_block lib
  bytes_to_block := eval_bytes_to_block lib
  pad_block := eval_pad_block hc lib
  hash_blocks := eval_hash_blocks hc lib
  next_layer := eval_next_layer hc lib
  compress_layer := eval_compress_layer hc lib
  hash := eval_hash hc lib
  hash_digest := eval_hash_digest hc lib
  digest_bytes := eval_digest_bytes lib
  address_to_fields := eval_address_to_fields lib
  address_to_fields_digestV := eval_address_to_fields_digestV lib
  address_from_fields := eval_address_from_fields lib
  verify_bytes_against_model := eval_verify_bytes_against_model hc lib
  verify_bytes_against := eval_verify_bytes_against hc lib
  bytes_to_addr := eval_bytes_to_addr hc lib
  bytes_to_addr_digest := eval_bytes_to_addr_digest hc lib
  pack_word := eval_pack_word lib
  pack_digest := eval_pack_digest lib

/-- Construct `Blake3Contracts s.world` directly from `checkBlake3World s = true` over any
`U32.Compatible F` field. -/
theorem Blake3Contracts.ofCheck (hc : U32.Compatible F) {s : Generic.Source F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofLibraryWorld hc (blake3LibraryWorld_of_check h)

/-- Construct `Blake3Contracts s.world` from `FieldCompatible64 F` (matching `TypedWorld`). -/
theorem Blake3Contracts.ofCheck64 (fc : FieldCompatible64 F) {s : Generic.Source F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck fc.toU32Compatible h

/-- Construct `Blake3Contracts s.world` from `FieldCompatible F` (matching `World`). -/
theorem Blake3Contracts.ofCheckFieldCompatible (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck (u32Compat_of_fieldCompatible fc) h

/-- Construct `Blake3Contracts s.world` over any prime field `ZMod p` with `3 * 2^32 ≤ p`. -/
theorem Blake3Contracts.ofCheckZMod (p : Nat) [Fact (Nat.Prime p)] (hp : 3 * U32.base ≤ p)
    {s : Generic.Source (ZMod p)} (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck (u32Compat_of_zmod p hp) h

/-- Construct `Blake3Contracts s.world` over the Goldilocks field `ZMod (2^64 - 2^32 + 1)`. -/
theorem Blake3Contracts.ofCheckGoldilocks
    {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck Aiur.Library.U32.Goldilocks.compatible h

/-! ### Concrete Smoke Check & Axiom Audit -/

/-- End-to-end Goldilocks smoke theorem: any prepared Goldilocks `Generic.Source` passing
`checkBlake3World` yields certified `EvalFn` contracts for `Blake3::hash`,
`Blake3::digest_bytes`, `Blake3::verify_bytes_against`, and `Blake3::compress_init`. -/
theorem goldilocks_blake3_smoke
    (s : Generic.Source Aiur.Library.U32.Goldilocks.F)
    (hchk : checkBlake3World s = true)
    (bytes : List UInt8) (native : Blake3.Pure.NativeInput bytes)
    (inp rHash rDig : SourceValue Aiur.Library.U32.Goldilocks.F)
    (h h1 h2 : Heap Aiur.Library.U32.Goldilocks.F)
    (hs : Stream h bytes inp)
    (evHash : EvalFn s.world "Blake3::hash" [inp] h rHash h1)
    (evDig : EvalFn s.world "Blake3::digest_bytes" [rHash] h1 rDig h2) :
    Heap.Extends h h2 ∧ rDig = digestV (Blake3.Pure.digest bytes) := by
  have c := Blake3Contracts.ofCheckGoldilocks hchk
  obtain ⟨ext, rfl, hdig⟩ := c.hash_digest hs native evHash
  obtain ⟨rfl, rfl⟩ := c.digest_bytes evDig
  exact ⟨ext, by rw [hdig]⟩

end BundledContracts

/-- info: 'IxCC.AiurBackend.Blake3Spec.blake3LibraryWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3LibraryWorld_of_check

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_compress

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_compress_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_compress_init

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_hash

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_hash_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_hash_digest

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_digest_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_digest_bytes

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_address_to_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_address_to_fields

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_address_from_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_address_from_fields

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_verify_bytes_against' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_verify_bytes_against

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_bytes_to_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_bytes_to_addr

/-- info: 'IxCC.AiurBackend.Blake3Spec.eval_pack_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_pack_digest

/-- info: 'IxCC.AiurBackend.Blake3Spec.Blake3Contracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3Contracts.ofCheck

/-- info: 'IxCC.AiurBackend.Blake3Spec.Blake3Contracts.ofCheck64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3Contracts.ofCheck64

/-- info: 'IxCC.AiurBackend.Blake3Spec.Blake3Contracts.ofCheckZMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3Contracts.ofCheckZMod

/-- info: 'IxCC.AiurBackend.Blake3Spec.Blake3Contracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3Contracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.Blake3Spec.goldilocks_blake3_smoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_blake3_smoke

end IxCC.AiurBackend.Blake3Spec
