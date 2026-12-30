import IxVM_A.Obs.Names
import IxVM_A_Refinement.Lib.Words
import IxVM_A_Refinement.Lib.WordOps
import IxVM_A_Refinement.Lib.WordHints
import Cryptix.CertiBlake2b
import Mathlib.Tactic.IntervalCases

/-! # RFC 7693 `BLAKE2b-512` refinement on `IxVM.Refinement.Obs.W` (`IxVM_A.source.world`)

Proves complete source-level refinement of the shared byte/word leaf primitives and all
`Blake2b512::*` functions reached by `B2M16::*` on `IxVM_A.source.world` against
`Cryptix.CertiBlake2b`, with zero hint-honesty assumptions and zero `IxCC*` / `MultiStark*` /
`Blake3World` imports:

* Leaf specs on `Obs.W`: `u8_toField_ix`, `u8_fromField_ix`, `u8_fromFields_ix`,
  `u8_xor_ix`, `u8_xorCheckRight_ix`, `u8_xorSplit7CheckRight_ix`, `u8_join7_ix`,
  `u32_fromFields_ix`, `u32_compact_ix`, `u64_fromField_ix`, `u64_isZero_ix`,
  `u64_wrappingSucc_ix`, `fields_isZero_ix`.
* `Blake2b512` refinement theorems on `Obs.W`: `lo32_refines`, `hi32_refines`,
  `u64_xor_refines`, `iv_refines`, `add3_xor_rotr32_refines`, `add2_xor_rotr24_refines`,
  `add3_xor_rotr16_refines`, `add2_xor_rotr63_refines`, `g_fn_refines`,
  `blake2b_round_refines`, `compress_refines`, `compress_pair_refines`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.Ingress

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.Obs (W)
open Cryptix.CertiBlake2b (Digest64 Block State iv rotR64 mix roundCol roundDiag round
  initCompressState finalizeCompress compress pair64Block)

/-! ## Value encodings for 8-bit bytes and 64-bit words -/

/-- A checked byte (`UInt8::U8`) as a Goldilocks field `SourceValue`. -/
abbrev bv64 (b : UInt8) : SourceValue F := .field (b.toNat : F)

theorem natCast_inj_goldilocks {a b : Nat}
    (ha : a < 18446744069414584321) (hb : b < 18446744069414584321)
    (h : (a : F) = (b : F)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

theorem bv64_ofNat {x : Nat} (hx : x < 256) : bv64 (UInt8.ofNat x) = .field (x : F) := by
  simp only [bv64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]

theorem bv64_inj {a b : UInt8} (h : bv64 a = bv64 b) : a = b :=
  UInt8.toNat_inj.mp (IxVM_A.natCast_inj (by have := a.toNat_lt; omega)
    (by have := b.toNat_lt; omega) (Value.field.inj h))

/-- The `i`-th little-endian byte of a `UInt64`. -/
def u64Byte (w : UInt64) (i : Nat) : UInt8 :=
  (w >>> (8 * i).toUInt64).toUInt8

theorem u64Byte_toNat (w : UInt64) (i : Nat) (hi : i < 8) :
    (u64Byte w i).toNat = (w.toNat / 2 ^ (8 * i)) % 256 := by
  unfold u64Byte
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have hmod : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    interval_cases i <;> decide
  rw [hmod, Nat.shiftRight_eq_div_pow]

theorem u64Byte_0 (w : UInt64) : (u64Byte w 0).toNat = w.toNat % 256 := by
  simpa using u64Byte_toNat w 0 (by decide)

theorem u64Byte_1 (w : UInt64) : (u64Byte w 1).toNat = w.toNat / 256 % 256 := by
  simpa using u64Byte_toNat w 1 (by decide)

theorem u64Byte_2 (w : UInt64) : (u64Byte w 2).toNat = w.toNat / 65536 % 256 := by
  simpa using u64Byte_toNat w 2 (by decide)

theorem u64Byte_3 (w : UInt64) : (u64Byte w 3).toNat = w.toNat / 16777216 % 256 := by
  simpa using u64Byte_toNat w 3 (by decide)

theorem u64Byte_4 (w : UInt64) : (u64Byte w 4).toNat = w.toNat / 4294967296 % 256 := by
  simpa using u64Byte_toNat w 4 (by decide)

theorem u64Byte_5 (w : UInt64) : (u64Byte w 5).toNat = w.toNat / 1099511627776 % 256 := by
  simpa using u64Byte_toNat w 5 (by decide)

theorem u64Byte_6 (w : UInt64) : (u64Byte w 6).toNat = w.toNat / 281474976710656 % 256 := by
  simpa using u64Byte_toNat w 6 (by decide)

theorem u64Byte_7 (w : UInt64) : (u64Byte w 7).toNat = w.toNat / 72057594037927936 % 256 := by
  simpa using u64Byte_toNat w 7 (by decide)

/-- Deployed `UInt64::U64 = [UInt8::U8; 8]` little-endian byte tuple. -/
def u64W (w : UInt64) : SourceValue F :=
  .tuple [bv64 (u64Byte w 0), bv64 (u64Byte w 1), bv64 (u64Byte w 2), bv64 (u64Byte w 3),
          bv64 (u64Byte w 4), bv64 (u64Byte w 5), bv64 (u64Byte w 6), bv64 (u64Byte w 7)]

theorem u64W_eq_u64Value (w : UInt64) : u64W w = IxVM.Refinement.TagN.u64Value w.toNat := by
  simp only [u64W, bv64, IxVM.Refinement.TagN.u64Value,
    u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3,
    u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]

theorem repU64_u64W (h : Heap F) (w : UInt64) : Aiur.Library.RepU64 h w (u64W w) := by
  rw [u64W_eq_u64Value]
  exact IxVM.Refinement.Deserialize.repU64_u64Value h w

theorem u64W_type (w : UInt64) : Value.type (u64W w) = .tuple (List.replicate 8 .field) := by
  simp [u64W, Value.type, bv64, List.replicate]

/-- Deployed `Blake2b512::Digest64 = [UInt64::U64; 8]`. -/
def digest64V (d : Digest64) : SourceValue F :=
  .tuple [u64W d.w0, u64W d.w1, u64W d.w2, u64W d.w3,
          u64W d.w4, u64W d.w5, u64W d.w6, u64W d.w7]

/-- Deployed `Blake2b512::Block128 = [UInt64::U64; 16]`. -/
def block128V (b : Block) : SourceValue F :=
  .tuple [u64W b.m0, u64W b.m1, u64W b.m2, u64W b.m3,
          u64W b.m4, u64W b.m5, u64W b.m6, u64W b.m7,
          u64W b.m8, u64W b.m9, u64W b.m10, u64W b.m11,
          u64W b.m12, u64W b.m13, u64W b.m14, u64W b.m15]

/-- Deployed `[UInt64::U64; 16]` compression working state. -/
def state16V (s : State) : SourceValue F :=
  .tuple [u64W s.v0, u64W s.v1, u64W s.v2, u64W s.v3,
          u64W s.v4, u64W s.v5, u64W s.v6, u64W s.v7,
          u64W s.v8, u64W s.v9, u64W s.v10, u64W s.v11,
          u64W s.v12, u64W s.v13, u64W s.v14, u64W s.v15]

/-- Construct a `UInt64` from eight little-endian bytes. -/
def u64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
    4294967296 * b4.toNat + 1099511627776 * b5.toNat +
    281474976710656 * b6.toNat + 72057594037927936 * b7.toNat)

theorem u64OfBytes_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat +
      281474976710656 * b6.toNat + 72057594037927936 * b7.toNat := by
  unfold u64OfBytes
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64W_ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64W (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) =
      .tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3, bv64 b4, bv64 b5, bv64 b6, bv64 b7] := by
  have h := u64OfBytes_toNat b0 b1 b2 b3 b4 b5 b6 b7
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [u64W, bv64, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_0, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_1, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_2, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_3, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_4, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_5, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_6, h]; omega
  · apply congrArg (fun n : Nat => (n : F)); rw [u64Byte_7, h]; omega

theorem u64W_const (w : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h : u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7 = w) :
    (.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3,
             bv64 b4, bv64 b5, bv64 b6, bv64 b7] : SourceValue F) = u64W w := by
  rw [← h, u64W_ofBytes]

theorem proj_u64W_ix {w : UInt64} {i : Nat} (hi : i < 8) :
    projectValue (u64W w) i = .ok (bv64 (u64Byte w i)) := by
  interval_cases i <;> rfl

theorem proj_digest64V_ix (d : Digest64) (i : Nat) (hi : i < 8) :
    projectValue (digest64V d) i =
      .ok (u64W (#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7][i]'hi)) := by
  interval_cases i <;> rfl

theorem proj_block128V_ix (m : Block) (i : Nat) (hi : i < 16) :
    projectValue (block128V m) i =
      .ok (u64W (#[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                   m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i]'hi)) := by
  interval_cases i <;> rfl

theorem proj_state16V_ix (s : State) (i : Nat) (hi : i < 16) :
    projectValue (state16V s) i =
      .ok (u64W (#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                   s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15][i]'hi)) := by
  interval_cases i <;> rfl

/-! ## Generic `ObsExpr` and scalar arithmetic helpers on `Obs.W` -/

theorem ok_inj_ix {x y : SourceValue F}
    (h : (Except.ok x : Except EvalError (SourceValue F)) = .ok y) : x = y :=
  Except.ok.inj h

theorem binop_add_ix {x y : F} {r : SourceValue F}
    (h : evalBinOp .add (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x + y) :=
  (Except.ok.inj h).symm

theorem binop_sub_ix {x y : F} {r : SourceValue F}
    (h : evalBinOp .sub (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x - y) :=
  (Except.ok.inj h).symm

theorem binop_mul_ix {x y : F} {r : SourceValue F}
    (h : evalBinOp .mul (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x * y) :=
  (Except.ok.inj h).symm

theorem binop_div_ix {x y : F} {r : SourceValue F} (hy : y ≠ 0)
    (h : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x / y) := by
  have e : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok (.field (x / y)) := by
    simp [evalBinOp, hy]
  rw [e] at h
  exact (Except.ok.inj h).symm

theorem base_ne_zero_ix : (4294967296 : F) ≠ 0 := by decide

theorem obs_find_head_ix {k : String} {v : SourceValue F} {rest : Environment F Nat} :
    ((k, v) :: rest).find? (·.1 == k) = some (k, v) := by
  simp

theorem obs_find_tail_ix {k k' : String} {v v' : SourceValue F} {rest : Environment F Nat}
    (hne : (k' == k) = false) (h : rest.find? (·.1 == k) = some (k, v)) :
    ((k', v') :: rest).find? (·.1 == k) = some (k, v) := by
  simp [hne, h]

local macro "find_loc_ix" : tactic =>
  `(tactic| repeat (first | exact obs_find_head_ix | apply obs_find_tail_ix (by decide)))

theorem obsVar_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.var name) h r h' cs) :
    r = v ∧ h' = h ∧ cs = [] := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨(Prod.mk.inj (Option.some.inj (l.symm.trans hlook))).2, rfl, rfl⟩

theorem obsIdx_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {v r : SourceValue F} {i : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.index (.var name) i) h r h' cs) :
    projectValue v i = .ok r ∧ h' = h := by
  obtain ⟨_, dv, hpr⟩ := d.index_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hlook dv
  exact ⟨hpr, rfl⟩

theorem obsLetBind_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.bind name) e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types ((name, v) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_bind_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

theorem obsLetWild_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue .wildcard e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types locals body hm r h' c2 := by
  obtain ⟨v, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_wildcard_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

theorem obsLetTuple2_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {x0 x1 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.tuple [.bind x0, .bind x1]) e body) h r h' cs) :
    ∃ v0 v1 hm c1 c2, ObsExpr W types locals e h (.tuple [v0, v1]) hm c1 ∧
      ObsExpr W types ((x0, v0) :: (x1, v1) :: locals) body hm r h' c2 := by
  obtain ⟨_, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_tuple_inv hmt
  obtain ⟨v0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨v1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
  exact ⟨v0, v1, hm, c1, c2, de, db⟩

theorem obsCall0_ix {locals : Environment F Nat} {name : String}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) []) h r h' cs) :
    ∃ cf, ObsFn W name [] h r h' cf := by
  obtain ⟨_, _, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨rfl, rfl, rfl⟩ := args.nil_inv
  exact ⟨cf, evf⟩

theorem obsCall1_ix {locals : Environment F Nat} {name : String}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0]) h r h' cs) :
    ∃ v0 hm c0 cf, ObsExpr W [] locals e0 h v0 hm c0 ∧ ObsFn W name [v0] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, _, c0, _, rfl, d0, a0, -⟩ := args.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a0.nil_inv
  exact ⟨v0, hm, c0, cf, d0, evf⟩

theorem obsCall2_ix {locals : Environment F Nat} {name : String}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1]) h r h' cs) :
    ∃ v0 v1 h1 hm c0 c1 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 hm c1 ∧
      ObsFn W name [v0, v1] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, _, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  exact ⟨v0, v1, h1, hm, c0, c1, cf, d0, d1, evf⟩

theorem obsCall3_ix {locals : Environment F Nat} {name : String}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2]) h r h' cs) :
    ∃ v0 v1 v2 h1 h2 hm c0 c1 c2 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 hm c2 ∧
      ObsFn W name [v0, v1, v2] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, _, _, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
  exact ⟨v0, v1, v2, h1, h2, hm, c0, c1, c2, cf, d0, d1, d2, evf⟩

theorem obsCall4_ix {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3]) h r h' cs) :
    ∃ v0 v1 v2 v3 h1 h2 h3 hm c0 c1 c2 c3 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 hm c3 ∧
      ObsFn W name [v0, v1, v2, v3] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, _, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, _, _, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  exact ⟨v0, v1, v2, v3, h1, h2, h3, hm, c0, c1, c2, c3, cf, d0, d1, d2, d3, evf⟩

theorem obsCall5_ix {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3, e4]) h r h' cs) :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4 hm c0 c1 c2 c3 c4 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 h4 c3 ∧
      ObsExpr W [] locals e4 h4 v4 hm c4 ∧
      ObsFn W name [v0, v1, v2, v3, v4] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, _, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, _, h4, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨v4, _, _, c4, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a5.nil_inv
  exact ⟨v0, v1, v2, v3, v4, h1, h2, h3, h4, hm, c0, c1, c2, c3, c4, cf, d0, d1, d2, d3, d4, evf⟩

theorem obsCall6_ix {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3, e4, e5]) h r h' cs) :
    ∃ v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm c0 c1 c2 c3 c4 c5 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 h4 c3 ∧
      ObsExpr W [] locals e4 h4 v4 h5 c4 ∧
      ObsExpr W [] locals e5 h5 v5 hm c5 ∧
      ObsFn W name [v0, v1, v2, v3, v4, v5] hm r h' cf := by
  obtain ⟨_, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, _, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, _, h4, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨v4, _, h5, c4, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨v5, _, _, c5, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a6.nil_inv
  exact ⟨v0, v1, v2, v3, v4, v5, h1, h2, h3, h4, h5, hm, c0, c1, c2, c3, c4, c5, cf,
    d0, d1, d2, d3, d4, d5, evf⟩

theorem obsAssertEq_ix {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {a : Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.builtin (.assertEq a) [e0, e1]) h r h' cs) :
    ∃ v h1 c0 c1, ObsExpr W types locals e0 h v h1 c0 ∧ ObsExpr W types locals e1 h1 v h' c1 := by
  obtain ⟨_, args, hap⟩ := d.builtin_inv
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨rfl, -⟩ := Builtin.assertEq_inv hap
  exact ⟨v0, h1, c0, c1, d0, d1⟩

theorem obsArray8_vars_ix {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, v0))
    (h1 : locals.find? (·.1 == n1) = some (n1, v1))
    (h2 : locals.find? (·.1 == n2) = some (n2, v2))
    (h3 : locals.find? (·.1 == n3) = some (n3, v3))
    (h4 : locals.find? (·.1 == n4) = some (n4, v4))
    (h5 : locals.find? (·.1 == n5) = some (n5, v5))
    (h6 : locals.find? (·.1 == n6) = some (n6, v6))
    (h7 : locals.find? (·.1 == n7) = some (n7, v7))
    (d : ObsExpr W [] locals
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h r h' cs) :
    r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] ∧ h' = h := by
  obtain ⟨_, args, rfl⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h1 d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h2 d2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h3 d3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h4 d4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h5 d5
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h6 d6
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h7 d7
  exact ⟨rfl, rfl⟩

/-! ## Global constant inversion (`UInt64::ZERO`, `UInt64::MAX`, `UInt8::BYTE_0`) -/

private def isU64ConstIx (bname : String) (e : Except EvalError (Aiur.Generic.Pattern F)) : Bool :=
  match e with
  | .ok (.repeat (.global n (some .field)) 8) => n == bname
  | _ => false

private theorem eq_of_isU64ConstIx {bname : String}
    {e : Except EvalError (Aiur.Generic.Pattern F)}
    (h : isU64ConstIx bname e = true) :
    e = .ok (.repeat (.global bname (some .field)) 8) := by
  unfold isU64ConstIx at h
  split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h

private theorem u64Zero_const_ix :
    W.constant "UInt64::ZERO" (Aiur.Generic.Ty.subst [] (.array .field 8)) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) :=
  eq_of_isU64ConstIx (by decide +kernel)

private theorem u64Max_const_ix :
    W.constant "UInt64::MAX" (Aiur.Generic.Ty.subst [] (.array .field 8)) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) :=
  eq_of_isU64ConstIx (by decide +kernel)

private theorem u8Byte0_const_ix :
    W.constant "UInt8::BYTE_0" (Aiur.Generic.Ty.subst [] .field) = .ok (.literal 0) :=
  eq_of_isLiteral (by decide +kernel)

private theorem u8Byte128_const_ix :
    W.constant "UInt8::BYTE_128" (Aiur.Generic.Ty.subst [] .field) =
      .ok (.literal ((128 : UInt8).toNat : F)) :=
  eq_of_isLiteral (by decide +kernel)

private theorem u8Byte255_const_ix :
    W.constant "UInt8::BYTE_255" (Aiur.Generic.Ty.subst [] .field) = .ok (.literal 255) :=
  eq_of_isLiteral (by decide +kernel)

theorem obsGlobal_u8_ix {locals : Environment F Nat} {name : String} {b : UInt8}
    (hc : W.constant name (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b.toNat : F)))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global name (some .field)) h r h' cs) :
    r = bv64 b ∧ h' = h := by
  obtain ⟨rfl, rfl, -⟩ := d.global_literal_inv hc
  exact ⟨rfl, rfl⟩

theorem obsConstU64_ix {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {w : UInt64}
    (h0 : W.constant n0 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b0.toNat : F)))
    (h1 : W.constant n1 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b1.toNat : F)))
    (h2 : W.constant n2 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b2.toNat : F)))
    (h3 : W.constant n3 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b3.toNat : F)))
    (h4 : W.constant n4 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b4.toNat : F)))
    (h5 : W.constant n5 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b5.toNat : F)))
    (h6 : W.constant n6 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b6.toNat : F)))
    (h7 : W.constant n7 (Aiur.Generic.Ty.subst [] .field) = .ok (.literal (b7.toNat : F)))
    (hw : u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7 = w)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.array [.global n0 (some .field), .global n1 (some .field), .global n2 (some .field),
               .global n3 (some .field), .global n4 (some .field), .global n5 (some .field),
               .global n6 (some .field), .global n7 (some .field)]) h r h' cs) :
    r = u64W w ∧ h' = h := by
  obtain ⟨_, args, rfl⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h0 d0
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h1 d1
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h2 d2
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h3 d3
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h4 d4
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h5 d5
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h6 d6
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix h7 d7
  exact ⟨u64W_const w b0 b1 b2 b3 b4 b5 b6 b7 hw, rfl⟩

theorem obsGlobal_byte0_ix {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global "UInt8::BYTE_0" (some .field)) h r h' cs) :
    r = bv64 0 ∧ h' = h :=
  obsGlobal_u8_ix u8Byte0_const_ix d

theorem obsGlobal_u64Zero_ix {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global "UInt64::ZERO" (some (.array .field 8))) h r h' cs) :
    r = u64W 0 ∧ h' = h := by
  cases d with
  | global lookup interpreted value =>
    rw [u64Zero_const_ix] at lookup
    cases lookup
    have hto : Consts.toExpr
        (.repeat (.global "UInt8::BYTE_0" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interpreted
    cases interpreted
    obtain ⟨_, dv, rfl⟩ := value.repeat_inv
    obtain ⟨rfl, rfl, -⟩ := dv.global_literal_inv u8Byte0_const_ix
    exact ⟨u64W_const 0 0 0 0 0 0 0 0 0 (by decide), rfl⟩

theorem obsGlobal_u64Max_ix {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global "UInt64::MAX" (some (.array .field 8))) h r h' cs) :
    r = u64W 0xffffffffffffffff ∧ h' = h := by
  cases d with
  | global lookup interpreted value =>
    rw [u64Max_const_ix] at lookup
    cases lookup
    have hto : Consts.toExpr
        (.repeat (.global "UInt8::BYTE_255" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interpreted
    cases interpreted
    obtain ⟨_, dv, rfl⟩ := value.repeat_inv
    obtain ⟨rfl, rfl, -⟩ := dv.global_literal_inv u8Byte255_const_ix
    exact ⟨u64W_const 0xffffffffffffffff 255 255 255 255 255 255 255 255 (by decide), rfl⟩

/-! ## Leaf specs on `IxVM.Refinement.Obs.W` -/

private def rawXorMapIx : Aiur.MapDecl := IxVM_A.coreTables.maps[3]'(by decide)
private def rawXorSplit7MapIx : Aiur.MapDecl := IxVM_A.coreTables.maps[8]'(by decide)

private theorem find_rawXorMap_ix :
    IxVM_A.coreTables.findMap? "UInt8::raw_xor" = some rawXorMapIx := by
  decide +kernel

private theorem find_rawXorSplit7Map_ix :
    IxVM_A.coreTables.findMap? "UInt8::raw_xor_split7" = some rawXorSplit7MapIx := by
  decide +kernel

private theorem rawXor_none_ix :
    IxVM_A.source.program.sourceFunction? "UInt8::raw_xor" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A.maps) (n := 3) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

private theorem rawXorSplit7_none_ix :
    IxVM_A.source.program.sourceFunction? "UInt8::raw_xor_split7" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A.maps) (n := 8) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

private theorem rawXor_mapCall_inv_ix {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A.source.tables "UInt8::raw_xor" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .field ((Nat.xor a b : Nat) : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A.source.tables "UInt8::raw_xor" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::raw_xor" = some map at found
    rw [find_rawXorMap_ix, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rawXorMapIx =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorsTable.rows := by
      simp only [Aiur.Program.mapRows, show rawXorMapIx.input = "UInt8::pair_inputs" from rfl,
        show rawXorMapIx.output = "UInt8::pair_xors" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairXors]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rawXorMapIx at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := IxVM.Refinement.KernelLevels.mem_zip_map_iff.mp mem
    rcases p with ⟨pa, pb⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, ha, hb, rfl, rfl, by simp [Constant.toValue, Value.mapAddress]⟩

private theorem rawXorSplit7_mapCall_inv_ix {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A.source.tables "UInt8::raw_xor_split7" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                  .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A.source.tables "UInt8::raw_xor_split7" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::raw_xor_split7" = some map at found
    rw [find_rawXorSplit7Map_ix, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rawXorSplit7MapIx =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorParts7Table.rows := by
      simp only [Aiur.Program.mapRows, show rawXorSplit7MapIx.input = "UInt8::pair_inputs" from rfl,
        show rawXorSplit7MapIx.output = "UInt8::pair_xor_parts7" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairXorParts7]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rawXorSplit7MapIx at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorParts7Table, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := IxVM.Refinement.KernelLevels.mem_zip_map_iff.mp mem
    rcases p with ⟨pa, pb⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, ha, hb, rfl, rfl, by simp [Constant.toValue, Value.mapAddress]⟩

theorem u8_toField_ix {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h :=
  IxVM.Refinement.Lib.u8_to_field_spec ev

theorem u8_fromField_ix {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::from_field" [x] h r h' cs) :
    ∃ b : UInt8, x = bv64 b ∧ r = bv64 b ∧ h' = h := by
  obtain ⟨rfl, rfl, b, hb⟩ := IxVM.Refinement.Lib.u8_from_field_spec ev
  exact ⟨b, hb, hb, rfl⟩

theorem u8_fromFields_ix {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::from_fields" [x, y] h r h' cs) :
    ∃ a b : UInt8, x = bv64 a ∧ y = bv64 b ∧ r = .tuple [bv64 a, bv64 b] ∧ h' = h := by
  obtain ⟨rfl, rfl, a, b, ha, hb, rfl, rfl⟩ :=
    IxVM.Refinement.KernelLevels.u8FromFields_eval_inv ev.erase
  exact ⟨UInt8.ofNat a, UInt8.ofNat b, (bv64_ofNat ha).symm, (bv64_ofNat hb).symm,
    by rw [bv64_ofNat ha, bv64_ofNat hb], rfl⟩

theorem u8_xor_ix {a b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor" [bv64 a, bv64 b] h r h' cs) :
    r = bv64 (a ^^^ b) ∧ h' = h :=
  IxVM.Refinement.Lib.u8_xor_spec (x := bv64 a) (y := bv64 b) rfl rfl ev

theorem u8_xorCheckRight_ix {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_check_right" [bv64 a, x] h r h' cs) :
    ∃ b : UInt8, x = bv64 b ∧ r = .tuple [bv64 (a ^^^ b), bv64 b] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.UInt8.xor_check_right.lookup
    (by simp [IxVM_A.UInt8.xor_check_right, ControlLower.hasControl]) ev
  simp only [IxVM_A.UInt8.xor_check_right, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, dargs, rfl⟩ := d0.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d1, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨_, _, _, _, _, _, _, da1, da2, evm⟩ := obsCall2_ix d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) d2
  obtain ⟨rfl, a', b', ha', hb', haeq, rfl, rfl⟩ :=
    rawXor_mapCall_inv_ix (EvalFn.map_row rawXor_none_ix evm.erase)
  have ha_eq : a.toNat = a' :=
    IxVM_A.natCast_inj (by have := a.toNat_lt; omega) (by omega) (Value.field.inj haeq)
  subst ha_eq
  refine ⟨UInt8.ofNat b', (bv64_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb']; rfl
  simp only [bv64, hx, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb']

theorem u8_xorSplit7CheckRight_ix {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split7_check_right" [bv64 a, x] h r h' cs) :
    ∃ b : UInt8, x = bv64 b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)], bv64 b] ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.UInt8.xor_split7_check_right.lookup
    (by simp [IxVM_A.UInt8.xor_split7_check_right, ControlLower.hasControl]) ev
  simp only [IxVM_A.UInt8.xor_split7_check_right, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, dargs, rfl⟩ := d0.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d1, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨_, _, _, _, _, _, _, da1, da2, evm⟩ := obsCall2_ix d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) d2
  obtain ⟨rfl, a', b', ha', hb', haeq, rfl, rfl⟩ :=
    rawXorSplit7_mapCall_inv_ix (EvalFn.map_row rawXorSplit7_none_ix evm.erase)
  have ha_eq : a.toNat = a' :=
    IxVM_A.natCast_inj (by have := a.toNat_lt; omega) (by omega) (Value.field.inj haeq)
  subst ha_eq
  refine ⟨UInt8.ofNat b', (bv64_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb']; rfl
  simp only [bv64, hx, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb']

theorem u8_join7_ix {r : SourceValue F} {x0 x1 y0 y1 : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::join7" [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]]
      h r h' cs) : r = .field (x0 + y1) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.UInt8.join7.lookup
    (by simp [IxVM_A.UInt8.join7, ControlLower.hasControl]) ev
  simp only [IxVM_A.UInt8.join7, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, d1, d2, op, -⟩ := d0.binary_inv
  obtain ⟨_, dv1, p1⟩ := d1.project_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv1
  obtain ⟨_, dv2, p2⟩ := d2.project_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv2
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [.field x0, .field x1]) 0 =
    .ok (.field x0) from rfl).symm.trans p1)
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [.field y0, .field y1]) 1 =
    .ok (.field y1) from rfl).symm.trans p2)
  exact ⟨binop_add_ix op, rfl⟩

theorem u32_fromFields_ix {raw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_fields" [raw] h r h' cs) :
    ∃ b0 b1 b2 b3 : UInt8, r = .tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3] ∧ h' = h := by
  obtain ⟨rfl, n0, n1, n2, n3, h0, h1, h2, h3, rfl⟩ :=
    IxVM.Refinement.KernelLevels.u32FromFields_eval_inv ev.erase
  exact ⟨UInt8.ofNat n0, UInt8.ofNat n1, UInt8.ofNat n2, UInt8.ofNat n3,
    by rw [bv64_ofNat h0, bv64_ofNat h1, bv64_ofNat h2, bv64_ofNat h3], rfl⟩

theorem u32_compact_ix {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::compact" [.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3]] h r h' cs) :
    r = .field ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : F) ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.UInt32.compact.lookup
    (by simp [IxVM_A.UInt32.compact, ControlLower.hasControl]) ev
  simp only [IxVM_A.UInt32.compact, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, da2, dm3, opa3, -⟩ := d0.binary_inv
  obtain ⟨_, _, _, _, _, da1, dm2, opa2, -⟩ := da2.binary_inv
  obtain ⟨_, _, _, _, _, dc0, dm1, opa1, -⟩ := da1.binary_inv
  obtain ⟨_, _, _, _, di0, ev0⟩ := obsCall1_ix dc0
  obtain ⟨p0, rfl⟩ := obsIdx_ix (by find_loc_ix) di0
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3]) 0 =
    .ok (bv64 b0) from rfl).symm.trans p0)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev0
  obtain ⟨_, _, _, _, _, dl1, dc1, opm1, -⟩ := dm1.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl1.literal_inv
  obtain ⟨_, _, _, _, di1, ev1⟩ := obsCall1_ix dc1
  obtain ⟨p1, rfl⟩ := obsIdx_ix (by find_loc_ix) di1
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3]) 1 =
    .ok (bv64 b1) from rfl).symm.trans p1)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev1
  obtain rfl := binop_mul_ix opm1; obtain rfl := binop_add_ix opa1
  obtain ⟨_, _, _, _, _, dl2, dc2, opm2, -⟩ := dm2.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl2.literal_inv
  obtain ⟨_, _, _, _, di2, ev2⟩ := obsCall1_ix dc2
  obtain ⟨p2, rfl⟩ := obsIdx_ix (by find_loc_ix) di2
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3]) 2 =
    .ok (bv64 b2) from rfl).symm.trans p2)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev2
  obtain rfl := binop_mul_ix opm2; obtain rfl := binop_add_ix opa2
  obtain ⟨_, _, _, _, _, dl3, dc3, opm3, -⟩ := dm3.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl3.literal_inv
  obtain ⟨_, _, _, _, di3, ev3⟩ := obsCall1_ix dc3
  obtain ⟨p3, rfl⟩ := obsIdx_ix (by find_loc_ix) di3
  obtain rfl := ok_inj_ix ((show projectValue (.tuple [bv64 b0, bv64 b1, bv64 b2, bv64 b3]) 3 =
    .ok (bv64 b3) from rfl).symm.trans p3)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev3
  obtain rfl := binop_mul_ix opm3; obtain rfl := binop_add_ix opa3
  refine ⟨?_, rfl⟩
  congr 1; push_cast; ring

theorem u64_fromField_ix {n : Nat} (hn : n < 2 ^ 56) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::from_field" [.field (n : F)] h r h' cs) :
    r = u64W n.toUInt64 ∧ h' = h := by
  obtain ⟨m, hm, hfeq, hr, hh⟩ := IxVM.Refinement.Lib.u64_from_field_spec ev
  have hnm : n = m := natCast_inj_goldilocks (by omega) (by omega) (Value.field.inj hfeq)
  subst hnm
  refine ⟨hr.trans ?_, hh⟩
  rw [u64W_eq_u64Value]
  congr 1
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem u64_isZero_ix {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::is_zero" [u64W w] h r h' cs) :
    r = .field (if w = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨hr, hh⟩ := IxVM.Refinement.Lib.u64_is_zero_spec (repU64_u64W h w) ev
  refine ⟨hr.trans ?_, hh⟩
  have hiff : (w.toNat = 0) ↔ (w = 0) :=
    ⟨fun h0 => UInt64.toNat_inj.mp h0, fun h0 => by subst h0; rfl⟩
  simp only [hiff]

theorem u64_wrappingSucc_ix {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::wrapping_succ" [u64W w] h r h' cs) :
    r = u64W (w + 1) ∧ h' = h := by
  obtain ⟨hr, hh⟩ := IxVM.Refinement.Lib.u64_wrapping_succ_spec (repU64_u64W h w) ev
  refine ⟨hr.trans ?_, hh⟩
  rw [u64W_eq_u64Value, UInt64.toNat_add]
  rfl

theorem fields_isZero_ix {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field x] h r h' cs) :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h :=
  IxVM.Refinement.Lib.is_zero_field ev

/-! ## Pure 64-bit byte-level arithmetic and rotation identities -/

theorem u64_lo32_toNat (w : UInt64) :
    w.toUInt32.toNat =
      (u64Byte w 0).toNat + 256 * (u64Byte w 1).toNat +
      65536 * (u64Byte w 2).toNat + 16777216 * (u64Byte w 3).toNat := by
  rw [UInt64.toNat_toUInt32, u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3]
  have hw := w.toNat_lt
  omega

theorem u64_hi32_toNat (w : UInt64) :
    (w >>> 32).toUInt32.toNat =
      (u64Byte w 4).toNat + 256 * (u64Byte w 5).toNat +
      65536 * (u64Byte w 6).toNat + 16777216 * (u64Byte w 7).toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
    u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]
  have hw := w.toNat_lt
  omega

private theorem u64_lo_hi_decomp (w : UInt64) :
    w.toNat = w.toUInt32.toNat + 4294967296 * (w >>> 32).toUInt32.toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32,
    Nat.shiftRight_eq_div_pow]
  have hw := w.toNat_lt
  omega

theorem u64_xor_bytes (a b : UInt64) :
    u64OfBytes (u64Byte a 0 ^^^ u64Byte b 0) (u64Byte a 1 ^^^ u64Byte b 1)
      (u64Byte a 2 ^^^ u64Byte b 2) (u64Byte a 3 ^^^ u64Byte b 3)
      (u64Byte a 4 ^^^ u64Byte b 4) (u64Byte a 5 ^^^ u64Byte b 5)
      (u64Byte a 6 ^^^ u64Byte b 6) (u64Byte a 7 ^^^ u64Byte b 7) = a ^^^ b := by
  have hbyte : ∀ (x : UInt64) (k i : Nat), k < 8 → i < 8 →
      (u64Byte x k).toNat.testBit i = x.toNat.testBit (8 * k + i) := by
    intro x k i hk hi
    rw [u64Byte_toNat x k hk, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  by_cases hj : j < 64
  · have hk : j / 8 < 8 := by omega
    have hi : j % 8 < 8 := by omega
    have hsum : 8 * (j / 8) + j % 8 = j := by omega
    have hlhs : (u64OfBytes (u64Byte a 0 ^^^ u64Byte b 0) (u64Byte a 1 ^^^ u64Byte b 1)
        (u64Byte a 2 ^^^ u64Byte b 2) (u64Byte a 3 ^^^ u64Byte b 3)
        (u64Byte a 4 ^^^ u64Byte b 4) (u64Byte a 5 ^^^ u64Byte b 5)
        (u64Byte a 6 ^^^ u64Byte b 6) (u64Byte a 7 ^^^ u64Byte b 7)).toNat.testBit j =
        (u64Byte a (j / 8) ^^^ u64Byte b (j / 8)).toNat.testBit (j % 8) := by
      set res := u64OfBytes (u64Byte a 0 ^^^ u64Byte b 0) (u64Byte a 1 ^^^ u64Byte b 1)
        (u64Byte a 2 ^^^ u64Byte b 2) (u64Byte a 3 ^^^ u64Byte b 3)
        (u64Byte a 4 ^^^ u64Byte b 4) (u64Byte a 5 ^^^ u64Byte b 5)
        (u64Byte a 6 ^^^ u64Byte b 6) (u64Byte a 7 ^^^ u64Byte b 7)
      have hres : res.toNat =
          (u64Byte a 0 ^^^ u64Byte b 0).toNat + 256 * (u64Byte a 1 ^^^ u64Byte b 1).toNat +
          65536 * (u64Byte a 2 ^^^ u64Byte b 2).toNat + 16777216 * (u64Byte a 3 ^^^ u64Byte b 3).toNat +
          4294967296 * (u64Byte a 4 ^^^ u64Byte b 4).toNat +
          1099511627776 * (u64Byte a 5 ^^^ u64Byte b 5).toNat +
          281474976710656 * (u64Byte a 6 ^^^ u64Byte b 6).toNat +
          72057594037927936 * (u64Byte a 7 ^^^ u64Byte b 7).toNat :=
        u64OfBytes_toNat _ _ _ _ _ _ _ _
      conv_lhs => rw [← hsum]
      rw [← hbyte res (j / 8) (j % 8) hk hi]
      congr 1
      have h0 := (u64Byte a 0 ^^^ u64Byte b 0).toNat_lt
      have h1 := (u64Byte a 1 ^^^ u64Byte b 1).toNat_lt
      have h2 := (u64Byte a 2 ^^^ u64Byte b 2).toNat_lt
      have h3 := (u64Byte a 3 ^^^ u64Byte b 3).toNat_lt
      have h4 := (u64Byte a 4 ^^^ u64Byte b 4).toNat_lt
      have h5 := (u64Byte a 5 ^^^ u64Byte b 5).toNat_lt
      have h6 := (u64Byte a 6 ^^^ u64Byte b 6).toNat_lt
      have h7 := (u64Byte a 7 ^^^ u64Byte b 7).toNat_lt
      rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
          j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7) with
        hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 <;> rw [hk0]
      · rw [u64Byte_0, hres]; omega
      · rw [u64Byte_1, hres]; omega
      · rw [u64Byte_2, hres]; omega
      · rw [u64Byte_3, hres]; omega
      · rw [u64Byte_4, hres]; omega
      · rw [u64Byte_5, hres]; omega
      · rw [u64Byte_6, hres]; omega
      · rw [u64Byte_7, hres]; omega
    rw [hlhs, UInt8.toNat_xor, Nat.testBit_xor, hbyte a (j / 8) (j % 8) hk hi,
      hbyte b (j / 8) (j % 8) hk hi, hsum]
  · have hl : (u64OfBytes (u64Byte a 0 ^^^ u64Byte b 0) (u64Byte a 1 ^^^ u64Byte b 1)
        (u64Byte a 2 ^^^ u64Byte b 2) (u64Byte a 3 ^^^ u64Byte b 3)
        (u64Byte a 4 ^^^ u64Byte b 4) (u64Byte a 5 ^^^ u64Byte b 5)
        (u64Byte a 6 ^^^ u64Byte b 6) (u64Byte a 7 ^^^ u64Byte b 7)).toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have ha : a.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hl, Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
    rfl

private theorem nat_lor_shift_eq_ix (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have hlow : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ i by omega]
    have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (k - i) :=
        Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
      obtain ⟨m, hm⟩ := heven
      rw [← Nat.zero_add i, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow,
        Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc, Nat.mul_comm b 2,
        Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hlow, Bool.or_false, hadd]
  · have hlow : a.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
    simp only [show k ≤ i by omega, decide_true, Bool.true_and]
    rw [Nat.mul_comm (2 ^ k) b, ← Nat.sub_add_cancel (show k ≤ i by omega),
      ← Nat.testBit_div_two_pow, Nat.sub_add_cancel (show k ≤ i by omega), hdiv]

private theorem rotR64_toNat_ix (w : UInt64) (r : Nat) (hr0 : 0 < r) (hr64 : r < 64) :
    (rotR64 w (UInt64.ofNat r)).toNat =
      w.toNat / 2 ^ r + (w.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  unfold rotR64
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  have hr_toNat : (UInt64.ofNat r).toNat = r := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hr_mod : (UInt64.ofNat r).toNat % 64 = r := by
    rw [hr_toNat]; exact Nat.mod_eq_of_lt hr64
  have hsub : (64 - UInt64.ofNat r).toNat % 64 = 64 - r := by
    have hsubEq : (UInt64.ofNat 64 - UInt64.ofNat r).toNat = 64 - r := by
      rw [UInt64.toNat_sub_of_le]
      · simp only [UInt64.toNat_ofNat']; omega
      · show (UInt64.ofNat r).toNat ≤ (UInt64.ofNat 64).toNat
        simp only [UInt64.toNat_ofNat']; omega
    change (UInt64.ofNat 64 - UInt64.ofNat r).toNat % 64 = 64 - r
    rw [hsubEq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hr_mod, hsub, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : (w.toNat * 2 ^ (64 - r)) % 2 ^ 64 = (w.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  have hlt : w.toNat / 2 ^ r < 2 ^ (64 - r) := by
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hw : w.toNat < 2 ^ r * 2 ^ (64 - r) := by rw [← hpow]; exact w.toNat_lt
    exact Nat.div_lt_of_lt_mul hw
  rw [hmod]
  exact nat_lor_shift_eq_ix _ _ (64 - r) hlt

private theorem u64_rotr32_bytes (w : UInt64) :
    u64OfBytes (u64Byte w 4) (u64Byte w 5) (u64Byte w 6) (u64Byte w 7)
      (u64Byte w 0) (u64Byte w 1) (u64Byte w 2) (u64Byte w 3) = rotR64 w 32 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3,
    u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]
  change _ = (rotR64 w (UInt64.ofNat 32)).toNat
  rw [rotR64_toNat_ix w 32 (by omega) (by omega)]
  have hw := w.toNat_lt
  omega

private theorem u64_rotr24_bytes (w : UInt64) :
    u64OfBytes (u64Byte w 3) (u64Byte w 4) (u64Byte w 5) (u64Byte w 6)
      (u64Byte w 7) (u64Byte w 0) (u64Byte w 1) (u64Byte w 2) = rotR64 w 24 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3,
    u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]
  change _ = (rotR64 w (UInt64.ofNat 24)).toNat
  rw [rotR64_toNat_ix w 24 (by omega) (by omega)]
  have hw := w.toNat_lt
  omega

private theorem u64_rotr16_bytes (w : UInt64) :
    u64OfBytes (u64Byte w 2) (u64Byte w 3) (u64Byte w 4) (u64Byte w 5)
      (u64Byte w 6) (u64Byte w 7) (u64Byte w 0) (u64Byte w 1) = rotR64 w 16 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3,
    u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]
  change _ = (rotR64 w (UInt64.ofNat 16)).toNat
  rw [rotR64_toNat_ix w 16 (by omega) (by omega)]
  have hw := w.toNat_lt
  omega

/-- Byte-level `join7` for `rotR64 w 63` (= `rotl1 w`). -/
private def join7bIx (prev curr : UInt8) : UInt8 :=
  UInt8.ofNat (prev.toNat / 128 + (curr.toNat % 128) * 2)

private theorem join7bIx_toNat (prev curr : UInt8) :
    (join7bIx prev curr).toNat = prev.toNat / 128 + (curr.toNat % 128) * 2 := by
  unfold join7bIx
  have hp := prev.toNat_lt
  have hc := curr.toNat_lt
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_rotr63_bytes (w : UInt64) :
    u64OfBytes (join7bIx (u64Byte w 7) (u64Byte w 0)) (join7bIx (u64Byte w 0) (u64Byte w 1))
      (join7bIx (u64Byte w 1) (u64Byte w 2)) (join7bIx (u64Byte w 2) (u64Byte w 3))
      (join7bIx (u64Byte w 3) (u64Byte w 4)) (join7bIx (u64Byte w 4) (u64Byte w 5))
      (join7bIx (u64Byte w 5) (u64Byte w 6)) (join7bIx (u64Byte w 6) (u64Byte w 7)) =
      rotR64 w 63 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, join7bIx_toNat, join7bIx_toNat, join7bIx_toNat, join7bIx_toNat,
    join7bIx_toNat, join7bIx_toNat, join7bIx_toNat, join7bIx_toNat,
    u64Byte_0, u64Byte_1, u64Byte_2, u64Byte_3, u64Byte_4, u64Byte_5, u64Byte_6, u64Byte_7]
  change _ = (rotR64 w (UInt64.ofNat 63)).toNat
  rw [rotR64_toNat_ix w 63 (by omega) (by omega)]
  have hw := w.toNat_lt
  omega

/-- Field-level 64-bit `add3` carry soundness over Goldilocks (`p = 2^64 - 2^32 + 1`). -/
private theorem u64_add3_sound (a b x res : UInt64)
    (c_lo c_hi : F)
    (hlo_def : c_lo =
      (((a.toUInt32.toNat : F) + (b.toUInt32.toNat : F) + (x.toUInt32.toNat : F)) -
        (res.toUInt32.toNat : F)) / (4294967296 : F))
    (hlo_poly : c_lo * (c_lo - 1) * (c_lo - 2) = 0)
    (hhi_def : c_hi =
      ((((a >>> 32).toUInt32.toNat : F) + ((b >>> 32).toUInt32.toNat : F) +
        ((x >>> 32).toUInt32.toNat : F) + c_lo) -
        ((res >>> 32).toUInt32.toNat : F)) / (4294967296 : F))
    (hhi_poly : c_hi * (c_hi - 1) * (c_hi - 2) = 0) :
    res = a + b + x := by
  have hcarry : ∀ c : F, c * (c - 1) * (c - 2) = 0 →
      ∃ k : Nat, k ≤ 2 ∧ c = (k : F) := by
    intro c hc
    rcases mul_eq_zero.mp hc with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by omega, by simpa using h0⟩
      · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
    · exact ⟨2, by omega, by simpa using sub_eq_zero.mp h2⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ base_ne_zero_ix] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ base_ne_zero_ix] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have ha := a.toUInt32.toNat_lt; have hb := b.toUInt32.toNat_lt
    have hx := x.toUInt32.toNat_lt; have hr := res.toUInt32.toNat_lt
    exact natCast_inj_goldilocks (by omega) (by omega) hlo_f
  have hhi_nat : (a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have ha := (a >>> 32).toUInt32.toNat_lt; have hb := (b >>> 32).toUInt32.toNat_lt
    have hx := (x >>> 32).toUInt32.toNat_lt; have hr := (res >>> 32).toUInt32.toNat_lt
    exact natCast_inj_goldilocks (by omega) (by omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add]
  have ha := u64_lo_hi_decomp a; have hb := u64_lo_hi_decomp b
  have hx := u64_lo_hi_decomp x; have hr := u64_lo_hi_decomp res
  have hrlt := res.toNat_lt
  omega

/-- Field-level 64-bit `add2` carry soundness over Goldilocks (`p = 2^64 - 2^32 + 1`). -/
private theorem u64_add2_sound (c d res : UInt64)
    (c_lo c_hi : F)
    (hlo_def : c_lo =
      (((c.toUInt32.toNat : F) + (d.toUInt32.toNat : F)) -
        (res.toUInt32.toNat : F)) / (4294967296 : F))
    (hlo_poly : c_lo * (c_lo - 1) = 0)
    (hhi_def : c_hi =
      ((((c >>> 32).toUInt32.toNat : F) + ((d >>> 32).toUInt32.toNat : F) + c_lo) -
        ((res >>> 32).toUInt32.toNat : F)) / (4294967296 : F))
    (hhi_poly : c_hi * (c_hi - 1) = 0) :
    res = c + d := by
  have hcarry : ∀ x : F, x * (x - 1) = 0 → ∃ k : Nat, k ≤ 1 ∧ x = (k : F) := by
    intro x hx
    rcases mul_eq_zero.mp hx with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((c.toUInt32.toNat + d.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ base_ne_zero_ix] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ base_ne_zero_ix] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : c.toUInt32.toNat + d.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have hc := c.toUInt32.toNat_lt; have hd := d.toUInt32.toNat_lt
    have hr := res.toUInt32.toNat_lt
    exact natCast_inj_goldilocks (by omega) (by omega) hlo_f
  have hhi_nat : (c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have hc := (c >>> 32).toUInt32.toNat_lt; have hd := (d >>> 32).toUInt32.toNat_lt
    have hr := (res >>> 32).toUInt32.toNat_lt
    exact natCast_inj_goldilocks (by omega) (by omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  have hc := u64_lo_hi_decomp c; have hd := u64_lo_hi_decomp d
  have hr := u64_lo_hi_decomp res; have hrlt := res.toNat_lt
  omega

/-! ## `Blake2b512::{lo32, hi32, u64_xor, iv}` -/

theorem lo32_refines {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::lo32" [u64W w] h r h' cs) :
    r = .field ((w.toUInt32.toNat : Nat) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.lo32.lookup
    (by simp [IxVM_A.Blake2b512.lo32, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.lo32, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, da2, dm3, opa3, -⟩ := d0.binary_inv
  obtain ⟨_, _, _, _, _, da1, dm2, opa2, -⟩ := da2.binary_inv
  obtain ⟨_, _, _, _, _, dc0, dm1, opa1, -⟩ := da1.binary_inv
  obtain ⟨_, _, _, _, di0, ev0⟩ := obsCall1_ix dc0
  obtain ⟨p0, rfl⟩ := obsIdx_ix (by find_loc_ix) di0
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p0)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev0
  obtain ⟨_, _, _, _, _, dl1, dc1, opm1, -⟩ := dm1.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl1.literal_inv
  obtain ⟨_, _, _, _, di1, ev1⟩ := obsCall1_ix dc1
  obtain ⟨p1, rfl⟩ := obsIdx_ix (by find_loc_ix) di1
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p1)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev1
  obtain rfl := binop_mul_ix opm1; obtain rfl := binop_add_ix opa1
  obtain ⟨_, _, _, _, _, dl2, dc2, opm2, -⟩ := dm2.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl2.literal_inv
  obtain ⟨_, _, _, _, di2, ev2⟩ := obsCall1_ix dc2
  obtain ⟨p2, rfl⟩ := obsIdx_ix (by find_loc_ix) di2
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p2)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev2
  obtain rfl := binop_mul_ix opm2; obtain rfl := binop_add_ix opa2
  obtain ⟨_, _, _, _, _, dl3, dc3, opm3, -⟩ := dm3.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl3.literal_inv
  obtain ⟨_, _, _, _, di3, ev3⟩ := obsCall1_ix dc3
  obtain ⟨p3, rfl⟩ := obsIdx_ix (by find_loc_ix) di3
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p3)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev3
  obtain rfl := binop_mul_ix opm3; obtain rfl := binop_add_ix opa3
  refine ⟨?_, rfl⟩
  rw [u64_lo32_toNat]; congr 1; push_cast; ring

theorem hi32_refines {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::hi32" [u64W w] h r h' cs) :
    r = .field (((w >>> 32).toUInt32.toNat : Nat) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.hi32.lookup
    (by simp [IxVM_A.Blake2b512.hi32, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.hi32, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, da2, dm3, opa3, -⟩ := d0.binary_inv
  obtain ⟨_, _, _, _, _, da1, dm2, opa2, -⟩ := da2.binary_inv
  obtain ⟨_, _, _, _, _, dc0, dm1, opa1, -⟩ := da1.binary_inv
  obtain ⟨_, _, _, _, di4, ev4⟩ := obsCall1_ix dc0
  obtain ⟨p4, rfl⟩ := obsIdx_ix (by find_loc_ix) di4
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p4)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev4
  obtain ⟨_, _, _, _, _, dl5, dc5, opm5, -⟩ := dm1.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl5.literal_inv
  obtain ⟨_, _, _, _, di5, ev5⟩ := obsCall1_ix dc5
  obtain ⟨p5, rfl⟩ := obsIdx_ix (by find_loc_ix) di5
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p5)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev5
  obtain rfl := binop_mul_ix opm5; obtain rfl := binop_add_ix opa1
  obtain ⟨_, _, _, _, _, dl6, dc6, opm6, -⟩ := dm2.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl6.literal_inv
  obtain ⟨_, _, _, _, di6, ev6⟩ := obsCall1_ix dc6
  obtain ⟨p6, rfl⟩ := obsIdx_ix (by find_loc_ix) di6
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p6)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev6
  obtain rfl := binop_mul_ix opm6; obtain rfl := binop_add_ix opa2
  obtain ⟨_, _, _, _, _, dl7, dc7, opm7, -⟩ := dm3.binary_inv
  obtain ⟨rfl, rfl, -⟩ := dl7.literal_inv
  obtain ⟨_, _, _, _, di7, ev7⟩ := obsCall1_ix dc7
  obtain ⟨p7, rfl⟩ := obsIdx_ix (by find_loc_ix) di7
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p7)
  obtain ⟨rfl, rfl⟩ := u8_toField_ix ev7
  obtain rfl := binop_mul_ix opm7; obtain rfl := binop_add_ix opa3
  refine ⟨?_, rfl⟩
  rw [u64_hi32_toNat]; congr 1; push_cast; ring

theorem u64_xor_refines {a b : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::u64_xor" [u64W a, u64W b] h r h' cs) :
    r = u64W (a ^^^ b) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.u64_xor.lookup
    (by simp [IxVM_A.Blake2b512.u64_xor, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.u64_xor, List.map, List.zip, List.zipWith] at d0
  have xorStep : ∀ {i : Nat} (hi : i < 8) {ha hb : Heap F} {v : SourceValue F} {c : List (Call F)},
      ObsExpr W [] [("a", u64W a), ("b", u64W b)]
        (.call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i]) ha v hb c →
      v = bv64 (u64Byte a i ^^^ u64Byte b i) ∧ hb = ha := by
    intro i hi ha hb v c dc
    obtain ⟨_, _, _, _, _, _, _, da, db, evx⟩ := obsCall2_ix dc
    obtain ⟨pa, rfl⟩ := obsIdx_ix (by find_loc_ix) da
    obtain rfl := ok_inj_ix ((proj_u64W_ix (w := a) hi).symm.trans pa)
    obtain ⟨pb, rfl⟩ := obsIdx_ix (by find_loc_ix) db
    obtain rfl := ok_inj_ix ((proj_u64W_ix (w := b) hi).symm.trans pb)
    exact u8_xor_ix evx
  obtain ⟨_, args, rfl⟩ := d0.array_inv
  obtain ⟨_, _, _, _, _, rfl, dx0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dx7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx0
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx1
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx2
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx3
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx4
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx5
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx6
  obtain ⟨rfl, rfl⟩ := xorStep (by decide) dx7
  rw [← u64_xor_bytes a b, u64W_ofBytes]
  exact ⟨rfl, rfl⟩

theorem iv_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::iv" [] h r h' cs) :
    r = digest64V iv ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.iv.lookup
    (by simp [IxVM_A.Blake2b512.iv, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.iv, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, args, rfl⟩ := d0.array_inv
  obtain ⟨_, _, _, _, _, rfl, dw0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 8) (b1 := 201) (b2 := 188) (b3 := 243)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (w := iv.w0)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw0
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 59) (b1 := 167) (b2 := 202) (b3 := 132)
    (b4 := 133) (b5 := 174) (b6 := 103) (b7 := 187) (w := iv.w1)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw1
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 43) (b1 := 248) (b2 := 148) (b3 := 254)
    (b4 := 114) (b5 := 243) (b6 := 110) (b7 := 60) (w := iv.w2)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw2
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 241) (b1 := 54) (b2 := 29) (b3 := 95)
    (b4 := 58) (b5 := 245) (b6 := 79) (b7 := 165) (w := iv.w3)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw3
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 209) (b1 := 130) (b2 := 230) (b3 := 173)
    (b4 := 127) (b5 := 82) (b6 := 14) (b7 := 81) (w := iv.w4)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw4
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 31) (b1 := 108) (b2 := 62) (b3 := 43)
    (b4 := 140) (b5 := 104) (b6 := 5) (b7 := 155) (w := iv.w5)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw5
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 107) (b1 := 189) (b2 := 65) (b3 := 251)
    (b4 := 171) (b5 := 217) (b6 := 131) (b7 := 31) (w := iv.w6)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw6
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 121) (b1 := 33) (b2 := 126) (b3 := 19)
    (b4 := 25) (b5 := 205) (b6 := 224) (b7 := 91) (w := iv.w7)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw7
  exact ⟨rfl, rfl⟩

/-! ## Fused 64-bit `add3`/`add2` + XOR + rotate primitives -/

private def u64WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array
    [.call "UInt8::to_field" (some []) [.index (.var v) 0],
     .call "UInt8::to_field" (some []) [.index (.var v) 1],
     .call "UInt8::to_field" (some []) [.index (.var v) 2],
     .call "UInt8::to_field" (some []) [.index (.var v) 3],
     .call "UInt8::to_field" (some []) [.index (.var v) 4],
     .call "UInt8::to_field" (some []) [.index (.var v) 5],
     .call "UInt8::to_field" (some []) [.index (.var v) 6],
     .call "UInt8::to_field" (some []) [.index (.var v) 7]]

private theorem obsU64WordFields_heap {locals : Environment F Nat} {v : String} {w : UInt64}
    (hv : locals.find? (·.1 == v) = some (v, u64W w))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (u64WordFieldsExpr v) h r h' cs) : h' = h := by
  obtain ⟨_, dargs, -⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  have step : ∀ {i : Nat} {ha hb : Heap F} {u : SourceValue F} {c : List (Call F)},
      ObsExpr W [] locals (.call "UInt8::to_field" (some []) [.index (.var v) i]) ha u hb c →
      hb = ha := by
    intro i ha hb u c dc
    obtain ⟨_, _, _, _, di, evc⟩ := obsCall1_ix dc
    obtain ⟨-, rfl⟩ := obsIdx_ix hv di
    exact (u8_toField_ix evc).2
  rw [step d7, step d6, step d5, step d4, step d3, step d2, step d1, step d0]

private theorem obsXorCheckStep_ix {locals : Environment F Nat}
    {vname : String} {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {xi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hw : locals.find? (·.1 == vname) = some (vname, u64W w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind xi, .bind ri])
        (.call "UInt8::xor_check_right" (some [])
          [.index (.var vname) i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (b : UInt8) (c' : List (Call F)),
      ObsExpr W [] ((xi, bv64 (u64Byte w i ^^^ b)) :: (ri, bv64 b) :: locals) body h r h' c' := by
  obtain ⟨_, _, _, _, c2, dc, db⟩ := obsLetTuple2_ix ev
  obtain ⟨_, _, _, _, _, _, _, du0, du1, evc⟩ := obsCall2_ix dc
  obtain ⟨pr0, rfl⟩ := obsIdx_ix hw du0
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_ix hraw du1
  obtain ⟨b, -, hr, rfl⟩ := u8_xorCheckRight_ix evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, c2, db⟩

private theorem obsXorSplit7CheckStep_ix {locals : Environment F Nat}
    {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {pi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hw : locals.find? (·.1 == "b") = some ("b", u64W w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split7_check_right" (some [])
          [.index (.var "b") i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (b : UInt8) (c' : List (Call F)),
      ObsExpr W []
        ((pi, .tuple [.field (((u64Byte w i ^^^ b).toNat / 128 : Nat) : F),
                      .field ((((u64Byte w i ^^^ b).toNat % 128) * 2 : Nat) : F)]) ::
         (ri, bv64 b) :: locals) body h r h' c' := by
  obtain ⟨_, _, _, _, c2, dc, db⟩ := obsLetTuple2_ix ev
  obtain ⟨_, _, _, _, _, _, _, du0, du1, evc⟩ := obsCall2_ix dc
  obtain ⟨pr0, rfl⟩ := obsIdx_ix hw du0
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_ix hraw du1
  obtain ⟨b, -, hr, rfl⟩ := u8_xorSplit7CheckRight_ix evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, c2, db⟩

private theorem obsJoin7_ix {locals : Environment F Nat} {n0 n1 : String}
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, .tuple [.field x0, .field x1]))
    (h1 : locals.find? (·.1 == n1) = some (n1, .tuple [.field y0, .field y1]))
    (d : ObsExpr W [] locals (.call "UInt8::join7" (some []) [.var n0, .var n1]) h r h' cs) :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, d0, d1, evc⟩ := obsCall2_ix d
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h1 d1
  exact u8_join7_ix evc

private def u64Add3XorRotrBody (xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "a", u64WordFieldsExpr "b", u64WordFieldsExpr xName]) "u64.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::lo32" (some []) [.var "a"])
                        (.call "Blake2b512::lo32" (some []) [.var "b"]))
          (.call "Blake2b512::lo32" (some []) [.var xName]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgLo, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))))
         (.binary .sub (.var "c_lo") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add
            (.binary .add (.call "Blake2b512::hi32" (some []) [.var "a"])
                          (.call "Blake2b512::hi32" (some []) [.var "b"]))
            (.call "Blake2b512::hi32" (some []) [.var xName]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgHi, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))))
         (.binary .sub (.var "c_hi") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "res",
    .array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7]]

private theorem obsU64Add3XorRotr_ix {a b x d : UInt64}
    {xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    (hx_ne_a : ("a" == xName) = false) (hx_ne_b : ("b" == xName) = false)
    (hx_ne_d : (xName == "d") = false)
    (hx_ne_raw : ("raw" == xName) = false) (hx_ne_res : ("res" == xName) = false)
    (hx_ne_clo : ("c_lo" == xName) = false)
    (hx_ne_x : ∀ s ∈ ["x0","r0","x1","r1","x2","r2","x3","r3","x4","r4","x5","r5","x6","r6","x7","r7"],
      (s == xName) = false)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (d0 : ObsExpr W [] [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)]
      (u64Add3XorRotrBody xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7) h r h' cs) :
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 rawV : SourceValue F) (cloF chiF : F)
      (cr : List (Call F)),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [u64W (a + b + x), v2] ∧
      ObsExpr W []
        (("c_hi", .field chiF) :: ("c_lo", .field cloF) :: ("res", u64W (a + b + x)) ::
         ("x7", bv64 (u64Byte d 7 ^^^ r7)) :: ("r7", bv64 r7) ::
         ("x6", bv64 (u64Byte d 6 ^^^ r6)) :: ("r6", bv64 r6) ::
         ("x5", bv64 (u64Byte d 5 ^^^ r5)) :: ("r5", bv64 r5) ::
         ("x4", bv64 (u64Byte d 4 ^^^ r4)) :: ("r4", bv64 r4) ::
         ("x3", bv64 (u64Byte d 3 ^^^ r3)) :: ("r3", bv64 r3) ::
         ("x2", bv64 (u64Byte d 2 ^^^ r2)) :: ("r2", bv64 r2) ::
         ("x1", bv64 (u64Byte d 1 ^^^ r1)) :: ("r1", bv64 r1) ::
         ("x0", bv64 (u64Byte d 0 ^^^ r0)) :: ("r0", bv64 r0) ::
         ("raw", rawV) :: [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)])
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' cr := by
  have hx0 : [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)].find? (·.1 == xName) =
      some (xName, u64W x) :=
    obs_find_tail_ix hx_ne_a (obs_find_tail_ix hx_ne_b obs_find_head_ix)
  have hd0 : [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)].find? (·.1 == "d") =
      some ("d", u64W d) :=
    obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) (obs_find_tail_ix hx_ne_d obs_find_head_ix))
  unfold u64Add3XorRotrBody at d0
  obtain ⟨rawV, _, _, _, dhint, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfa, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfb, dt2, -⟩ := dt1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfx, dt3, -⟩ := dt2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt3.nil_inv
  have h1a := obsU64WordFields_heap (by find_loc_ix) dwfa
  have h1b := obsU64WordFields_heap (by find_loc_ix) dwfb
  have h1x := obsU64WordFields_heap hx0 dwfx
  subst h1a h1b h1x
  have hd1 := obs_find_tail_ix (k' := "raw") (v' := rawV) (by decide) hd0
  obtain ⟨r0, _, d2⟩ := obsXorCheckStep_ix (by decide) hd1 obs_find_head_ix d1
  obtain ⟨r1, _, d3⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)) (by find_loc_ix) d2
  obtain ⟨r2, _, d4⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))) (by find_loc_ix) d3
  obtain ⟨r3, _, d5⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
        (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))))) (by find_loc_ix) d4
  obtain ⟨r4, _, d6⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
        (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
          (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))))))) (by find_loc_ix) d5
  obtain ⟨r5, _, d7⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
        (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
          (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
            (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))))))))) (by find_loc_ix) d6
  obtain ⟨r6, _, d8⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
        (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
          (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
            (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
              (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))))))))))) (by find_loc_ix) d7
  obtain ⟨r7, _, d9⟩ := obsXorCheckStep_ix (by decide)
    (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
      (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
        (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
          (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
            (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
              (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide)
                (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd1)))))))))))))) (by find_loc_ix) d8
  obtain ⟨_, _, _, _, dres, d10⟩ := obsLetBind_ix d9
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) dres
  let resW := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv64 r0, bv64 r1, bv64 r2, bv64 r3,
      bv64 r4, bv64 r5, bv64 r6, bv64 r7] : SourceValue F) = u64W resW :=
    (u64W_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  have hx_res : (("res", u64W resW) ::
      ("x7", bv64 (u64Byte d 7 ^^^ r7)) :: ("r7", bv64 r7) ::
      ("x6", bv64 (u64Byte d 6 ^^^ r6)) :: ("r6", bv64 r6) ::
      ("x5", bv64 (u64Byte d 5 ^^^ r5)) :: ("r5", bv64 r5) ::
      ("x4", bv64 (u64Byte d 4 ^^^ r4)) :: ("r4", bv64 r4) ::
      ("x3", bv64 (u64Byte d 3 ^^^ r3)) :: ("r3", bv64 r3) ::
      ("x2", bv64 (u64Byte d 2 ^^^ r2)) :: ("r2", bv64 r2) ::
      ("x1", bv64 (u64Byte d 1 ^^^ r1)) :: ("r1", bv64 r1) ::
      ("x0", bv64 (u64Byte d 0 ^^^ r0)) :: ("r0", bv64 r0) ::
      ("raw", rawV) :: [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)]).find?
        (·.1 == xName) = some (xName, u64W x) :=
    obs_find_tail_ix hx_ne_res <|
    obs_find_tail_ix (hx_ne_x "x7" (by decide)) <| obs_find_tail_ix (hx_ne_x "r7" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x6" (by decide)) <| obs_find_tail_ix (hx_ne_x "r6" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x5" (by decide)) <| obs_find_tail_ix (hx_ne_x "r5" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x4" (by decide)) <| obs_find_tail_ix (hx_ne_x "r4" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x3" (by decide)) <| obs_find_tail_ix (hx_ne_x "r3" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x2" (by decide)) <| obs_find_tail_ix (hx_ne_x "r2" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x1" (by decide)) <| obs_find_tail_ix (hx_ne_x "r1" (by decide)) <|
    obs_find_tail_ix (hx_ne_x "x0" (by decide)) <| obs_find_tail_ix (hx_ne_x "r0" (by decide)) <|
    obs_find_tail_ix hx_ne_raw hx0
  -- c_lo
  obtain ⟨_, _, _, _, dclo, d11⟩ := obsLetBind_ix d10
  obtain ⟨_, _, _, _, _, dsubL, dlitL, opdivL, -⟩ := dclo.binary_inv
  obtain ⟨_, _, _, _, _, daddL2, dlr, opsubL, -⟩ := dsubL.binary_inv
  obtain ⟨_, _, _, _, _, daddL1, dlx, opaddL2, -⟩ := daddL2.binary_inv
  obtain ⟨_, _, _, _, _, dla, dlb, opaddL1, -⟩ := daddL1.binary_inv
  obtain ⟨_, _, _, _, dva, eva⟩ := obsCall1_ix dla
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dva
  obtain ⟨rfl, rfl⟩ := lo32_refines eva
  obtain ⟨_, _, _, _, dvb, evb⟩ := obsCall1_ix dlb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvb
  obtain ⟨rfl, rfl⟩ := lo32_refines evb
  obtain rfl := binop_add_ix opaddL1
  obtain ⟨_, _, _, _, dvx, evx⟩ := obsCall1_ix dlx
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hx_res dvx
  obtain ⟨rfl, rfl⟩ := lo32_refines evx
  obtain rfl := binop_add_ix opaddL2
  obtain ⟨_, _, _, _, dvr, evr⟩ := obsCall1_ix dlr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvr
  obtain ⟨rfl, rfl⟩ := lo32_refines evr
  obtain rfl := binop_sub_ix opsubL
  obtain ⟨rfl, rfl, rfl⟩ := dlitL.literal_inv
  obtain rfl := binop_div_ix base_ne_zero_ix opdivL
  -- constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0)
  obtain ⟨_, _, _, _, dassL, d12⟩ := obsLetWild_ix d11
  obtain ⟨_, _, _, _, dlhsL, drhsL⟩ := obsAssertEq_ix dassL
  obtain ⟨rfl, rfl, rfl⟩ := drhsL.literal_inv
  obtain ⟨_, _, _, _, _, dmulL1, dsubL2, opmulL2, -⟩ := dlhsL.binary_inv
  obtain ⟨_, _, _, _, _, dcl1, dsubL1, opmulL1, -⟩ := dmulL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dcl1
  obtain ⟨_, _, _, _, _, dcl2, d1L, opsubL1, -⟩ := dsubL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dcl2
  obtain ⟨rfl, rfl, rfl⟩ := d1L.literal_inv
  obtain rfl := binop_sub_ix opsubL1; obtain rfl := binop_mul_ix opmulL1
  obtain ⟨_, _, _, _, _, dcl3, d2L, opsubL2, -⟩ := dsubL2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dcl3
  obtain ⟨rfl, rfl, rfl⟩ := d2L.literal_inv
  obtain rfl := binop_sub_ix opsubL2
  have hclo_poly := (Value.field.inj (binop_mul_ix opmulL2)).symm
  -- c_hi
  obtain ⟨_, _, _, _, dchi, d13⟩ := obsLetBind_ix d12
  obtain ⟨_, _, _, _, _, dsubH, dlitH, opdivH, -⟩ := dchi.binary_inv
  obtain ⟨_, _, _, _, _, daddH3, dhr, opsubH, -⟩ := dsubH.binary_inv
  obtain ⟨_, _, _, _, _, daddH2, dclv, opaddH3, -⟩ := daddH3.binary_inv
  obtain ⟨_, _, _, _, _, daddH1, dhx, opaddH2, -⟩ := daddH2.binary_inv
  obtain ⟨_, _, _, _, _, dha, dhb, opaddH1, -⟩ := daddH1.binary_inv
  obtain ⟨_, _, _, _, dvaH, evaH⟩ := obsCall1_ix dha
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvaH
  obtain ⟨rfl, rfl⟩ := hi32_refines evaH
  obtain ⟨_, _, _, _, dvbH, evbH⟩ := obsCall1_ix dhb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvbH
  obtain ⟨rfl, rfl⟩ := hi32_refines evbH
  obtain rfl := binop_add_ix opaddH1
  obtain ⟨_, _, _, _, dvxH, evxH⟩ := obsCall1_ix dhx
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (obs_find_tail_ix hx_ne_clo hx_res) dvxH
  obtain ⟨rfl, rfl⟩ := hi32_refines evxH
  obtain rfl := binop_add_ix opaddH2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dclv
  obtain rfl := binop_add_ix opaddH3
  obtain ⟨_, _, _, _, dvrH, evrH⟩ := obsCall1_ix dhr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvrH
  obtain ⟨rfl, rfl⟩ := hi32_refines evrH
  obtain rfl := binop_sub_ix opsubH
  obtain ⟨rfl, rfl, rfl⟩ := dlitH.literal_inv
  obtain rfl := binop_div_ix base_ne_zero_ix opdivH
  -- constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0)
  obtain ⟨_, _, _, _, dassH, d14⟩ := obsLetWild_ix d13
  obtain ⟨_, _, _, _, dlhsH, drhsH⟩ := obsAssertEq_ix dassH
  obtain ⟨rfl, rfl, rfl⟩ := drhsH.literal_inv
  obtain ⟨_, _, _, _, _, dmulH1, dsubH2, opmulH2, -⟩ := dlhsH.binary_inv
  obtain ⟨_, _, _, _, _, dch1, dsubH1, opmulH1, -⟩ := dmulH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dch1
  obtain ⟨_, _, _, _, _, dch2, d1H, opsubH1, -⟩ := dsubH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dch2
  obtain ⟨rfl, rfl, rfl⟩ := d1H.literal_inv
  obtain rfl := binop_sub_ix opsubH1; obtain rfl := binop_mul_ix opmulH1
  obtain ⟨_, _, _, _, _, dch3, d2H, opsubH2, -⟩ := dsubH2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dch3
  obtain ⟨rfl, rfl, rfl⟩ := d2H.literal_inv
  obtain rfl := binop_sub_ix opsubH2
  have hchi_poly := (Value.field.inj (binop_mul_ix opmulH2)).symm
  have hsum : resW = a + b + x :=
    u64_add3_sound a b x resW _ _ rfl hclo_poly rfl hchi_poly
  rw [hsum] at d14
  obtain ⟨_, dargs, rfl⟩ := d14.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, _, _, _, _, rfl, darr, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvres
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawV, _, _, _, hsum, rfl, darr⟩

private theorem u64Byte_xor_ofBytes (d : UInt64) (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (w : UInt64)
    (hw : u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = w) :
    u64Byte (d ^^^ w) 0 = u64Byte d 0 ^^^ r0 ∧
    u64Byte (d ^^^ w) 1 = u64Byte d 1 ^^^ r1 ∧
    u64Byte (d ^^^ w) 2 = u64Byte d 2 ^^^ r2 ∧
    u64Byte (d ^^^ w) 3 = u64Byte d 3 ^^^ r3 ∧
    u64Byte (d ^^^ w) 4 = u64Byte d 4 ^^^ r4 ∧
    u64Byte (d ^^^ w) 5 = u64Byte d 5 ^^^ r5 ∧
    u64Byte (d ^^^ w) 6 = u64Byte d 6 ^^^ r6 ∧
    u64Byte (d ^^^ w) 7 = u64Byte d 7 ^^^ r7 := by
  subst hw
  have htot := u64OfBytes_toNat (u64Byte d 0 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 0)
    (u64Byte d 1 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 1)
    (u64Byte d 2 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 2)
    (u64Byte d 3 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 3)
    (u64Byte d 4 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 4)
    (u64Byte d 5 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 5)
    (u64Byte d 6 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 6)
    (u64Byte d 7 ^^^ u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 7)
  have hru := u64OfBytes_toNat r0 r1 r2 r3 r4 r5 r6 r7
  have hr0 := r0.toNat_lt; have hr1 := r1.toNat_lt; have hr2 := r2.toNat_lt; have hr3 := r3.toNat_lt
  have hr4 := r4.toNat_lt; have hr5 := r5.toNat_lt; have hr6 := r6.toNat_lt; have hr7 := r7.toNat_lt
  have hb0 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 0 = r0 := UInt8.toNat_inj.mp (by rw [u64Byte_0, hru]; omega)
  have hb1 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 1 = r1 := UInt8.toNat_inj.mp (by rw [u64Byte_1, hru]; omega)
  have hb2 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 2 = r2 := UInt8.toNat_inj.mp (by rw [u64Byte_2, hru]; omega)
  have hb3 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 3 = r3 := UInt8.toNat_inj.mp (by rw [u64Byte_3, hru]; omega)
  have hb4 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 4 = r4 := UInt8.toNat_inj.mp (by rw [u64Byte_4, hru]; omega)
  have hb5 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 5 = r5 := UInt8.toNat_inj.mp (by rw [u64Byte_5, hru]; omega)
  have hb6 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 6 = r6 := UInt8.toNat_inj.mp (by rw [u64Byte_6, hru]; omega)
  have hb7 : u64Byte (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 7 = r7 := UInt8.toNat_inj.mp (by rw [u64Byte_7, hru]; omega)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at htot
  rw [← u64_xor_bytes, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hx0 := (u64Byte d 0 ^^^ r0).toNat_lt; have hx1 := (u64Byte d 1 ^^^ r1).toNat_lt
  have hx2 := (u64Byte d 2 ^^^ r2).toNat_lt; have hx3 := (u64Byte d 3 ^^^ r3).toNat_lt
  have hx4 := (u64Byte d 4 ^^^ r4).toNat_lt; have hx5 := (u64Byte d 5 ^^^ r5).toNat_lt
  have hx6 := (u64Byte d 6 ^^^ r6).toNat_lt; have hx7 := (u64Byte d 7 ^^^ r7).toNat_lt
  refine ⟨UInt8.toNat_inj.mp (by rw [u64Byte_0, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_1, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_2, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_3, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_4, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_5, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_6, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64Byte_7, htot]; omega)⟩

theorem add3_xor_rotr32_refines {a b x d : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add3_xor_rotr32" [u64W a, u64W b, u64W x, u64W d] h r h' cs) :
    r = .tuple [u64W (a + b + x), u64W (rotR64 (d ^^^ (a + b + x)) 32)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.add3_xor_rotr32.lookup
    (by simp [IxVM_A.Blake2b512.add3_xor_rotr32, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", u64W a), ("b", u64W b), ("x", u64W x), ("d", u64W d)]
    (u64Add3XorRotrBody "x" "blake2b add3 c_lo" "blake2b add3 c_hi"
      "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, hw, rfl, darr⟩ :=
    obsU64Add3XorRotr_ix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d0
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64Byte_xor_ofBytes d r0 r1 r2 r3 r4 r5 r6 r7 (a + b + x) hw
  have hrot : (.tuple [bv64 (u64Byte d 4 ^^^ r4), bv64 (u64Byte d 5 ^^^ r5), bv64 (u64Byte d 6 ^^^ r6),
      bv64 (u64Byte d 7 ^^^ r7), bv64 (u64Byte d 0 ^^^ r0), bv64 (u64Byte d 1 ^^^ r1), bv64 (u64Byte d 2 ^^^ r2),
      bv64 (u64Byte d 3 ^^^ r3)] : SourceValue F) = u64W (rotR64 (d ^^^ (a + b + x)) 32) := by
    rw [← u64W_ofBytes, ← u64_rotr32_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (a + b + x), v]) hrot, rfl⟩

theorem add3_xor_rotr16_refines {a b y d : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add3_xor_rotr16" [u64W a, u64W b, u64W y, u64W d] h r h' cs) :
    r = .tuple [u64W (a + b + y), u64W (rotR64 (d ^^^ (a + b + y)) 16)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.add3_xor_rotr16.lookup
    (by simp [IxVM_A.Blake2b512.add3_xor_rotr16, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", u64W a), ("b", u64W b), ("y", u64W y), ("d", u64W d)]
    (u64Add3XorRotrBody "y" "blake2b add3b c_lo" "blake2b add3b c_hi"
      "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, hw, rfl, darr⟩ :=
    obsU64Add3XorRotr_ix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d0
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64Byte_xor_ofBytes d r0 r1 r2 r3 r4 r5 r6 r7 (a + b + y) hw
  have hrot : (.tuple [bv64 (u64Byte d 2 ^^^ r2), bv64 (u64Byte d 3 ^^^ r3), bv64 (u64Byte d 4 ^^^ r4),
      bv64 (u64Byte d 5 ^^^ r5), bv64 (u64Byte d 6 ^^^ r6), bv64 (u64Byte d 7 ^^^ r7), bv64 (u64Byte d 0 ^^^ r0),
      bv64 (u64Byte d 1 ^^^ r1)] : SourceValue F) = u64W (rotR64 (d ^^^ (a + b + y)) 16) := by
    rw [← u64W_ofBytes, ← u64_rotr16_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (a + b + y), v]) hrot, rfl⟩

private def u64Add2TailExpr (msgLo msgHi : String) (tail : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "Blake2b512::lo32" (some []) [.var "c"])
                      (.call "Blake2b512::lo32" (some []) [.var "d"]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgLo, runtimeCheck := false })
      [.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::hi32" (some []) [.var "c"])
                        (.call "Blake2b512::hi32" (some []) [.var "d"]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgHi, runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  tail

private theorem obsU64Add2Tail_ix {locals : Environment F Nat}
    {c d : UInt64} {r0 r1 r2 r3 r4 r5 r6 r7 : UInt8} {msgLo msgHi : String}
    {tail : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hc : locals.find? (·.1 == "c") = some ("c", u64W c))
    (hd : locals.find? (·.1 == "d") = some ("d", u64W d))
    (hr0 : locals.find? (·.1 == "r0") = some ("r0", bv64 r0))
    (hr1 : locals.find? (·.1 == "r1") = some ("r1", bv64 r1))
    (hr2 : locals.find? (·.1 == "r2") = some ("r2", bv64 r2))
    (hr3 : locals.find? (·.1 == "r3") = some ("r3", bv64 r3))
    (hr4 : locals.find? (·.1 == "r4") = some ("r4", bv64 r4))
    (hr5 : locals.find? (·.1 == "r5") = some ("r5", bv64 r5))
    (hr6 : locals.find? (·.1 == "r6") = some ("r6", bv64 r6))
    (hr7 : locals.find? (·.1 == "r7") = some ("r7", bv64 r7))
    (d9 : ObsExpr W [] locals (u64Add2TailExpr msgLo msgHi tail) h r h' cs) :
    ∃ (cloF chiF : F) (ct : List (Call F)),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = c + d ∧
      ObsExpr W [] (("c_hi", .field chiF) :: ("c_lo", .field cloF) :: ("res", u64W (c + d)) :: locals)
        tail h r h' ct := by
  unfold u64Add2TailExpr at d9
  obtain ⟨_, _, _, _, dres, d10⟩ := obsLetBind_ix d9
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 dres
  let resW := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv64 r0, bv64 r1, bv64 r2, bv64 r3,
      bv64 r4, bv64 r5, bv64 r6, bv64 r7] : SourceValue F) = u64W resW :=
    (u64W_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  obtain ⟨_, _, _, _, dclo, d11⟩ := obsLetBind_ix d10
  obtain ⟨_, _, _, _, _, dsubL, dlitL, opdivL, -⟩ := dclo.binary_inv
  obtain ⟨_, _, _, _, _, daddL, dlr, opsubL, -⟩ := dsubL.binary_inv
  obtain ⟨_, _, _, _, _, dlc, dld, opaddL, -⟩ := daddL.binary_inv
  obtain ⟨_, _, _, _, dvc, evc⟩ := obsCall1_ix dlc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (obs_find_tail_ix (by decide) hc) dvc
  obtain ⟨rfl, rfl⟩ := lo32_refines evc
  obtain ⟨_, _, _, _, dvd, evd⟩ := obsCall1_ix dld
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (obs_find_tail_ix (by decide) hd) dvd
  obtain ⟨rfl, rfl⟩ := lo32_refines evd
  obtain rfl := binop_add_ix opaddL
  obtain ⟨_, _, _, _, dvr, evr⟩ := obsCall1_ix dlr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvr
  obtain ⟨rfl, rfl⟩ := lo32_refines evr
  obtain rfl := binop_sub_ix opsubL
  obtain ⟨rfl, rfl, rfl⟩ := dlitL.literal_inv
  obtain rfl := binop_div_ix base_ne_zero_ix opdivL
  obtain ⟨_, _, _, _, dassL, d12⟩ := obsLetWild_ix d11
  obtain ⟨_, _, _, _, dlhsL, drhsL⟩ := obsAssertEq_ix dassL
  obtain ⟨rfl, rfl, rfl⟩ := drhsL.literal_inv
  obtain ⟨_, _, _, _, _, dcl1, dsubL1, opmulL, -⟩ := dlhsL.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dcl1
  obtain ⟨_, _, _, _, _, dcl2, d1L, opsubL1, -⟩ := dsubL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dcl2
  obtain ⟨rfl, rfl, rfl⟩ := d1L.literal_inv
  obtain rfl := binop_sub_ix opsubL1
  have hclo_poly := (Value.field.inj (binop_mul_ix opmulL)).symm
  obtain ⟨_, _, _, _, dchi, d13⟩ := obsLetBind_ix d12
  obtain ⟨_, _, _, _, _, dsubH, dlitH, opdivH, -⟩ := dchi.binary_inv
  obtain ⟨_, _, _, _, _, daddH2, dhr, opsubH, -⟩ := dsubH.binary_inv
  obtain ⟨_, _, _, _, _, daddH1, dclv, opaddH2, -⟩ := daddH2.binary_inv
  obtain ⟨_, _, _, _, _, dhc, dhd, opaddH1, -⟩ := daddH1.binary_inv
  obtain ⟨_, _, _, _, dvcH, evcH⟩ := obsCall1_ix dhc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hc)) dvcH
  obtain ⟨rfl, rfl⟩ := hi32_refines evcH
  obtain ⟨_, _, _, _, dvdH, evdH⟩ := obsCall1_ix dhd
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (obs_find_tail_ix (by decide) (obs_find_tail_ix (by decide) hd)) dvdH
  obtain ⟨rfl, rfl⟩ := hi32_refines evdH
  obtain rfl := binop_add_ix opaddH1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dclv
  obtain rfl := binop_add_ix opaddH2
  obtain ⟨_, _, _, _, dvrH, evrH⟩ := obsCall1_ix dhr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvrH
  obtain ⟨rfl, rfl⟩ := hi32_refines evrH
  obtain rfl := binop_sub_ix opsubH
  obtain ⟨rfl, rfl, rfl⟩ := dlitH.literal_inv
  obtain rfl := binop_div_ix base_ne_zero_ix opdivH
  obtain ⟨_, _, _, _, dassH, d14⟩ := obsLetWild_ix d13
  obtain ⟨_, _, _, _, dlhsH, drhsH⟩ := obsAssertEq_ix dassH
  obtain ⟨rfl, rfl, rfl⟩ := drhsH.literal_inv
  obtain ⟨_, _, _, _, _, dch1, dsubH1, opmulH, -⟩ := dlhsH.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dch1
  obtain ⟨_, _, _, _, _, dch2, d1H, opsubH1, -⟩ := dsubH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dch2
  obtain ⟨rfl, rfl, rfl⟩ := d1H.literal_inv
  obtain rfl := binop_sub_ix opsubH1
  have hchi_poly := (Value.field.inj (binop_mul_ix opmulH)).symm
  have hsum : resW = c + d :=
    u64_add2_sound c d resW _ _ rfl hclo_poly rfl hchi_poly
  rw [hsum] at d14
  exact ⟨_, _, _, hsum, d14⟩

private def u64Add2XorRotr24Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8) (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  u64Add2TailExpr "blake2b add2 c_lo" "blake2b add2 c_hi"
    (.tuple [.var "res",
      .array [.var "x3", .var "x4", .var "x5", .var "x6", .var "x7", .var "x0", .var "x1", .var "x2"]])

theorem add2_xor_rotr24_refines {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add2_xor_rotr24" [u64W c, u64W d, u64W b] h r h' cs) :
    r = .tuple [u64W (c + d), u64W (rotR64 (b ^^^ (c + d)) 24)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.add2_xor_rotr24.lookup
    (by simp [IxVM_A.Blake2b512.add2_xor_rotr24, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", u64W c), ("d", u64W d), ("b", u64W b)]
    u64Add2XorRotr24Body h r h' cs at d0
  unfold u64Add2XorRotr24Body at d0
  obtain ⟨_, _, _, _, dhint, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1c := obsU64WordFields_heap (by find_loc_ix) dwfc
  have h1d := obsU64WordFields_heap (by find_loc_ix) dwfd
  subst h1c h1d
  obtain ⟨r0, _, d2⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d1
  obtain ⟨r1, _, d3⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d2
  obtain ⟨r2, _, d4⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d3
  obtain ⟨r3, _, d5⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d4
  obtain ⟨r4, _, d6⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d5
  obtain ⟨r5, _, d7⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d6
  obtain ⟨r6, _, d8⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d7
  obtain ⟨r7, _, d9⟩ := obsXorCheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d8
  obtain ⟨_, _, _, hw, dtail⟩ := obsU64Add2Tail_ix (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) d9
  obtain ⟨_, dargs, rfl⟩ := dtail.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, darr, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvres
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64Byte_xor_ofBytes b r0 r1 r2 r3 r4 r5 r6 r7 (c + d) hw
  have hrot : (.tuple [bv64 (u64Byte b 3 ^^^ r3), bv64 (u64Byte b 4 ^^^ r4), bv64 (u64Byte b 5 ^^^ r5),
      bv64 (u64Byte b 6 ^^^ r6), bv64 (u64Byte b 7 ^^^ r7), bv64 (u64Byte b 0 ^^^ r0), bv64 (u64Byte b 1 ^^^ r1),
      bv64 (u64Byte b 2 ^^^ r2)] : SourceValue F) = u64W (rotR64 (b ^^^ (c + d)) 24) := by
    rw [← u64W_ofBytes, ← u64_rotr24_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (c + d), v]) hrot, rfl⟩

private def u64Add2XorRotr63Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8) (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "p4", .bind "r4"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "p5", .bind "r5"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "p6", .bind "r6"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "p7", .bind "r7"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  u64Add2TailExpr "blake2b add2b c_lo" "blake2b add2b c_hi"
    (.letValue (.bind "rot")
      (.array
        [.call "UInt8::join7" (some []) [.var "p7", .var "p0"],
         .call "UInt8::join7" (some []) [.var "p0", .var "p1"],
         .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
         .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
         .call "UInt8::join7" (some []) [.var "p3", .var "p4"],
         .call "UInt8::join7" (some []) [.var "p4", .var "p5"],
         .call "UInt8::join7" (some []) [.var "p5", .var "p6"],
         .call "UInt8::join7" (some []) [.var "p6", .var "p7"]])
      (.tuple [.var "res", .var "rot"]))

theorem add2_xor_rotr63_refines {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add2_xor_rotr63" [u64W c, u64W d, u64W b] h r h' cs) :
    r = .tuple [u64W (c + d), u64W (rotR64 (b ^^^ (c + d)) 63)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.add2_xor_rotr63.lookup
    (by simp [IxVM_A.Blake2b512.add2_xor_rotr63, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", u64W c), ("d", u64W d), ("b", u64W b)]
    u64Add2XorRotr63Body h r h' cs at d0
  unfold u64Add2XorRotr63Body at d0
  obtain ⟨_, _, _, _, dhint, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1c := obsU64WordFields_heap (by find_loc_ix) dwfc
  have h1d := obsU64WordFields_heap (by find_loc_ix) dwfd
  subst h1c h1d
  obtain ⟨r0, _, d2⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d1
  obtain ⟨r1, _, d3⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d2
  obtain ⟨r2, _, d4⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d3
  obtain ⟨r3, _, d5⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d4
  obtain ⟨r4, _, d6⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d5
  obtain ⟨r5, _, d7⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d6
  obtain ⟨r6, _, d8⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d7
  obtain ⟨r7, _, d9⟩ := obsXorSplit7CheckStep_ix (by decide) (by find_loc_ix) (by find_loc_ix) d8
  obtain ⟨_, _, _, hw, dtail⟩ := obsU64Add2Tail_ix (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix) d9
  obtain ⟨_, _, _, _, drot, dret⟩ := obsLetBind_ix dtail
  obtain ⟨_, dargs, rfl⟩ := drot.array_inv
  obtain ⟨_, _, _, _, _, rfl, dj0, a1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj0
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj1
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj2
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj3
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj4
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj5
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj6
  obtain ⟨rfl, rfl⟩ := obsJoin7_ix (by find_loc_ix) (by find_loc_ix) dj7
  obtain ⟨_, drargs, rfl⟩ := dret.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dr1, -⟩ := drargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dvrot, dr2, -⟩ := dr1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dr2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvres
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvrot
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64Byte_xor_ofBytes b r0 r1 r2 r3 r4 r5 r6 r7 (c + d) hw
  have hjoin : ∀ p q : UInt8,
      (.field (((p.toNat / 128 : Nat) : F) + (((q.toNat % 128) * 2 : Nat) : F)) : SourceValue F) =
        bv64 (join7bIx p q) := by
    intro p q
    simp only [bv64, join7bIx_toNat, Nat.cast_add]
  have hrot : (.tuple [
      .field ((((u64Byte b 7 ^^^ r7).toNat / 128 : Nat) : F) + ((((u64Byte b 0 ^^^ r0).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 0 ^^^ r0).toNat / 128 : Nat) : F) + ((((u64Byte b 1 ^^^ r1).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 1 ^^^ r1).toNat / 128 : Nat) : F) + ((((u64Byte b 2 ^^^ r2).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 2 ^^^ r2).toNat / 128 : Nat) : F) + ((((u64Byte b 3 ^^^ r3).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 3 ^^^ r3).toNat / 128 : Nat) : F) + ((((u64Byte b 4 ^^^ r4).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 4 ^^^ r4).toNat / 128 : Nat) : F) + ((((u64Byte b 5 ^^^ r5).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 5 ^^^ r5).toNat / 128 : Nat) : F) + ((((u64Byte b 6 ^^^ r6).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64Byte b 6 ^^^ r6).toNat / 128 : Nat) : F) + ((((u64Byte b 7 ^^^ r7).toNat % 128) * 2 : Nat) : F))] :
      SourceValue F) = u64W (rotR64 (b ^^^ (c + d)) 63) := by
    simp only [hjoin]
    rw [← u64W_ofBytes, ← u64_rotr63_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (c + d), v]) hrot, rfl⟩

/-! ## `Blake2b512::g_fn` and `Blake2b512::blake2b_round` -/

theorem g_fn_refines {a b c d x y : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::g_fn" [u64W a, u64W b, u64W c, u64W d, u64W x, u64W y] h r h' cs) :
    let m := mix a b c d x y
    r = .tuple [u64W m.1, u64W m.2.1, u64W m.2.2.1, u64W m.2.2.2] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.g_fn.lookup
    (by simp [IxVM_A.Blake2b512.g_fn, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.g_fn, List.map, List.zip, List.zipWith] at d0
  -- let (a, d) = add3_xor_rotr32(a, b, x, d)
  obtain ⟨_, _, _, _, _, dc1, d1⟩ := obsLetTuple2_ix d0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, da1, db1, dx1, dd1, ev1⟩ := obsCall4_ix dc1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dx1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dd1
  obtain ⟨h1, rfl⟩ := add3_xor_rotr32_refines ev1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1
  rcases h1 with ⟨rfl, rfl⟩
  -- let (c, b) = add2_xor_rotr24(c, d, b)
  obtain ⟨_, _, _, _, _, dc2, d2⟩ := obsLetTuple2_ix d1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dc2v, dd2v, db2v, ev2⟩ := obsCall3_ix dc2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dc2v
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dd2v
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db2v
  obtain ⟨h2, rfl⟩ := add2_xor_rotr24_refines ev2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  rcases h2 with ⟨rfl, rfl⟩
  -- let (a, d) = add3_xor_rotr16(a, b, y, d)
  obtain ⟨_, _, _, _, _, dc3, d3⟩ := obsLetTuple2_ix d2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, da3, db3, dy3, dd3, ev3⟩ := obsCall4_ix dc3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) da3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dy3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dd3
  obtain ⟨h3, rfl⟩ := add3_xor_rotr16_refines ev3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  rcases h3 with ⟨rfl, rfl⟩
  -- let (c, b) = add2_xor_rotr63(c, d, b)
  obtain ⟨_, _, _, _, _, dc4, d4⟩ := obsLetTuple2_ix d3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dc4v, dd4v, db4v, ev4⟩ := obsCall3_ix dc4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dc4v
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dd4v
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db4v
  obtain ⟨h4, rfl⟩ := add2_xor_rotr63_refines ev4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h4
  rcases h4 with ⟨rfl, rfl⟩
  -- [a, b, c, d]
  obtain ⟨_, args, rfl⟩ := d4.array_inv
  obtain ⟨_, _, _, _, _, rfl, dva, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dvb, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dvc, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dvd, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dva
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dvd
  exact ⟨rfl, rfl⟩

private theorem obsLetArray4_ix {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3]) e body) h r h' cs) :
    ∃ v0 v1 v2 v3 hm c1 c2, ObsExpr W [] locals e h (.tuple [v0, v1, v2, v3]) hm c1 ∧
      ObsExpr W [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: (n3, v3) :: locals) body hm r h' c2 := by
  obtain ⟨_, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_array_inv hmt
  obtain ⟨v0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨v1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨v2, _, _, _, rfl, mt2, ml3, rfl⟩ := matchListWith_cons_inv ml2
  obtain rfl := matchPattern_bind_inv mt2
  obtain ⟨v3, _, _, _, rfl, mt3, ml4, rfl⟩ := matchListWith_cons_inv ml3
  obtain rfl := matchPattern_bind_inv mt3
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml4
  exact ⟨v0, v1, v2, v3, hm, c1, c2, de, db⟩

theorem blake2b_round_refines {s : State} {pm : Block} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::blake2b_round" [state16V s, block128V pm] h r h' cs) :
    r = state16V (roundDiag (roundCol s pm) pm) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.blake2b_round.lookup
    (by simp [IxVM_A.Blake2b512.blake2b_round, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.blake2b_round, List.map, List.zip, List.zipWith] at d0
  have colStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i0 i1 i2 i3 j0 j1 : Nat} (hi0 : i0 < 16) (hi1 : i1 < 16) (hi2 : i2 < 16) (hi3 : i3 < 16)
      (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)},
      locals.find? (·.1 == "v") = some ("v", state16V s) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      ObsExpr W [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.index (.var "v") i0, .index (.var "v") i1, .index (.var "v") i2,
             .index (.var "v") i3, .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he c →
      let sv := #[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                  s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix sv[i0] sv[i1] sv[i2] sv[i3] mv[j0] mv[j1]
      ∃ c', ObsExpr W [] ((n0, u64W g.1) :: (n1, u64W g.2.1) ::
        (n2, u64W g.2.2.1) :: (n3, u64W g.2.2.2) :: locals) body hb res he c' := by
    intro locals n0 n1 n2 n3 i0 i1 i2 i3 j0 j1 hi0 hi1 hi2 hi3 hj0 hj1 body hb he res c hv hm de
    obtain ⟨_, _, _, _, _, _, c2, dc, db⟩ := obsLetArray4_ix de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      da0, da1, da2, da3, da4, da5, evg⟩ := obsCall6_ix dc
    obtain ⟨p0, rfl⟩ := obsIdx_ix hv da0; obtain rfl := ok_inj_ix ((proj_state16V_ix s i0 hi0).symm.trans p0)
    obtain ⟨p1, rfl⟩ := obsIdx_ix hv da1; obtain rfl := ok_inj_ix ((proj_state16V_ix s i1 hi1).symm.trans p1)
    obtain ⟨p2, rfl⟩ := obsIdx_ix hv da2; obtain rfl := ok_inj_ix ((proj_state16V_ix s i2 hi2).symm.trans p2)
    obtain ⟨p3, rfl⟩ := obsIdx_ix hv da3; obtain rfl := ok_inj_ix ((proj_state16V_ix s i3 hi3).symm.trans p3)
    obtain ⟨p4, rfl⟩ := obsIdx_ix hm da4; obtain rfl := ok_inj_ix ((proj_block128V_ix pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := obsIdx_ix hm da5; obtain rfl := ok_inj_ix ((proj_block128V_ix pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := g_fn_refines evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨c2, db⟩
  have diagStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {w0 w1 w2 w3 : UInt64} {j0 j1 : Nat} (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)},
      locals.find? (·.1 == n0) = some (n0, u64W w0) →
      locals.find? (·.1 == n1) = some (n1, u64W w1) →
      locals.find? (·.1 == n2) = some (n2, u64W w2) →
      locals.find? (·.1 == n3) = some (n3, u64W w3) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      ObsExpr W [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3, .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he c →
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix w0 w1 w2 w3 mv[j0] mv[j1]
      ∃ c', ObsExpr W [] ((n0, u64W g.1) :: (n1, u64W g.2.1) ::
        (n2, u64W g.2.2.1) :: (n3, u64W g.2.2.2) :: locals) body hb res he c' := by
    intro locals n0 n1 n2 n3 w0 w1 w2 w3 j0 j1 hj0 hj1 body hb he res c h0 h1 h2 h3 hm de
    obtain ⟨_, _, _, _, _, _, c2, dc, db⟩ := obsLetArray4_ix de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      da0, da1, da2, da3, da4, da5, evg⟩ := obsCall6_ix dc
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h0 da0
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h1 da1
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h2 da2
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h3 da3
    obtain ⟨p4, rfl⟩ := obsIdx_ix hm da4; obtain rfl := ok_inj_ix ((proj_block128V_ix pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := obsIdx_ix hm da5; obtain rfl := ok_inj_ix ((proj_block128V_ix pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := g_fn_refines evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨c2, db⟩
  obtain ⟨_, d1⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc_ix) (by find_loc_ix) d0
  obtain ⟨_, d2⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc_ix) (by find_loc_ix) d1
  obtain ⟨_, d3⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc_ix) (by find_loc_ix) d2
  obtain ⟨_, d4⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc_ix) (by find_loc_ix) d3
  obtain ⟨_, d5⟩ := diagStep (by decide) (by decide) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) d4
  obtain ⟨_, d6⟩ := diagStep (by decide) (by decide) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) d5
  obtain ⟨_, d7⟩ := diagStep (by decide) (by decide) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) d6
  obtain ⟨_, d8⟩ := diagStep (by decide) (by decide) (by find_loc_ix) (by find_loc_ix) (by find_loc_ix)
    (by find_loc_ix) (by find_loc_ix) d7
  obtain ⟨_, args, rfl⟩ := d8.array_inv
  obtain ⟨_, _, _, _, _, rfl, dv0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv8, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv9, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv10, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv11, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv12, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv13, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv14, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv5
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv6
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv7
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv8
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv9
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv10
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv11
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv12
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv13
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv14
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dv15
  exact ⟨rfl, rfl⟩

/-! ## `Blake2b512::compress` and `Blake2b512::compress_pair` -/

private theorem obsRoundPerm_ix {locals : Environment F Nat} {s : State} {m : Block}
    {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
    (h0 : i0 < 16) (h1 : i1 < 16) (h2 : i2 < 16) (h3 : i3 < 16)
    (h4 : i4 < 16) (h5 : i5 < 16) (h6 : i6 < 16) (h7 : i7 < 16)
    (h8 : i8 < 16) (h9 : i9 < 16) (h10 : i10 < 16) (h11 : i11 < 16)
    (h12 : i12 < 16) (h13 : i13 < 16) (h14 : i14 < 16) (h15 : i15 < 16)
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : ObsExpr W [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some [])
          [.var "v",
           .array [.index (.var "m") i0, .index (.var "m") i1, .index (.var "m") i2, .index (.var "m") i3,
                   .index (.var "m") i4, .index (.var "m") i5, .index (.var "m") i6, .index (.var "m") i7,
                   .index (.var "m") i8, .index (.var "m") i9, .index (.var "m") i10, .index (.var "m") i11,
                   .index (.var "m") i12, .index (.var "m") i13, .index (.var "m") i14, .index (.var "m") i15]])
        body) hb res he cs) :
    let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
    let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                       mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
    ∃ c', ObsExpr W [] (("v", state16V (roundDiag (roundCol s pm) pm)) :: locals) body hb res he c' := by
  obtain ⟨_, _, _, c2, dc, db⟩ := obsLetBind_ix d
  obtain ⟨_, _, _, _, _, _, _, dv, darr, evr⟩ := obsCall2_ix dc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hv dv
  obtain ⟨_, args, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d8, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d9, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d10, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d11, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d12, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d13, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d14, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨p0, rfl⟩ := obsIdx_ix hm d0; obtain rfl := ok_inj_ix ((proj_block128V_ix m i0 h0).symm.trans p0)
  obtain ⟨p1, rfl⟩ := obsIdx_ix hm d1; obtain rfl := ok_inj_ix ((proj_block128V_ix m i1 h1).symm.trans p1)
  obtain ⟨p2, rfl⟩ := obsIdx_ix hm d2; obtain rfl := ok_inj_ix ((proj_block128V_ix m i2 h2).symm.trans p2)
  obtain ⟨p3, rfl⟩ := obsIdx_ix hm d3; obtain rfl := ok_inj_ix ((proj_block128V_ix m i3 h3).symm.trans p3)
  obtain ⟨p4, rfl⟩ := obsIdx_ix hm d4; obtain rfl := ok_inj_ix ((proj_block128V_ix m i4 h4).symm.trans p4)
  obtain ⟨p5, rfl⟩ := obsIdx_ix hm d5; obtain rfl := ok_inj_ix ((proj_block128V_ix m i5 h5).symm.trans p5)
  obtain ⟨p6, rfl⟩ := obsIdx_ix hm d6; obtain rfl := ok_inj_ix ((proj_block128V_ix m i6 h6).symm.trans p6)
  obtain ⟨p7, rfl⟩ := obsIdx_ix hm d7; obtain rfl := ok_inj_ix ((proj_block128V_ix m i7 h7).symm.trans p7)
  obtain ⟨p8, rfl⟩ := obsIdx_ix hm d8; obtain rfl := ok_inj_ix ((proj_block128V_ix m i8 h8).symm.trans p8)
  obtain ⟨p9, rfl⟩ := obsIdx_ix hm d9; obtain rfl := ok_inj_ix ((proj_block128V_ix m i9 h9).symm.trans p9)
  obtain ⟨p10, rfl⟩ := obsIdx_ix hm d10; obtain rfl := ok_inj_ix ((proj_block128V_ix m i10 h10).symm.trans p10)
  obtain ⟨p11, rfl⟩ := obsIdx_ix hm d11; obtain rfl := ok_inj_ix ((proj_block128V_ix m i11 h11).symm.trans p11)
  obtain ⟨p12, rfl⟩ := obsIdx_ix hm d12; obtain rfl := ok_inj_ix ((proj_block128V_ix m i12 h12).symm.trans p12)
  obtain ⟨p13, rfl⟩ := obsIdx_ix hm d13; obtain rfl := ok_inj_ix ((proj_block128V_ix m i13 h13).symm.trans p13)
  obtain ⟨p14, rfl⟩ := obsIdx_ix hm d14; obtain rfl := ok_inj_ix ((proj_block128V_ix m i14 h14).symm.trans p14)
  obtain ⟨p15, rfl⟩ := obsIdx_ix hm d15; obtain rfl := ok_inj_ix ((proj_block128V_ix m i15 h15).symm.trans p15)
  let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
              m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
  let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                     mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
  change ObsFn W "Blake2b512::blake2b_round" [state16V s, block128V pm] _ _ _ _ at evr
  obtain ⟨rfl, rfl⟩ := blake2b_round_refines evr
  exact ⟨c2, db⟩

private theorem obsRoundDirect_ix {locals : Environment F Nat} {s : State} {m : Block}
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : ObsExpr W [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"])
        body) hb res he cs) :
    ∃ c', ObsExpr W [] (("v", state16V (roundDiag (roundCol s m) m)) :: locals) body hb res he c' := by
  obtain ⟨_, _, _, c2, dc, db⟩ := obsLetBind_ix d
  obtain ⟨_, _, _, _, _, _, _, dv, dm, evr⟩ := obsCall2_ix dc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hv dv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hm dm
  obtain ⟨rfl, rfl⟩ := blake2b_round_refines evr
  exact ⟨c2, db⟩

private theorem obsFinXor_ix {locals : Environment F Nat} {hd : Digest64} {s : State}
    {i : Nat} (hi : i < 8) {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (d : ObsExpr W [] locals
      (.call "Blake2b512::u64_xor" (some [])
        [.index (.var "h") i,
         .call "Blake2b512::u64_xor" (some []) [.index (.var "v") i, .index (.var "v") (i + 8)]])
      hb res he cs) :
    res = u64W ((#[hd.w0, hd.w1, hd.w2, hd.w3, hd.w4, hd.w5, hd.w6, hd.w7][i]'hi) ^^^
      ((#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
          s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15][i]'(show i < 16 by omega)) ^^^
       (#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
          s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15][i + 8]'(show i + 8 < 16 by omega)))) ∧
      he = hb := by
  obtain ⟨_, _, _, _, _, _, _, dhi, dinner, evouter⟩ := obsCall2_ix d
  obtain ⟨phi, rfl⟩ := obsIdx_ix hh dhi
  obtain rfl := ok_inj_ix ((proj_digest64V_ix hd i hi).symm.trans phi)
  obtain ⟨_, _, _, _, _, _, _, dvi, dvi8, evin⟩ := obsCall2_ix dinner
  obtain ⟨pvi, rfl⟩ := obsIdx_ix hv dvi
  obtain rfl := ok_inj_ix ((proj_state16V_ix s i (by omega)).symm.trans pvi)
  obtain ⟨pvi8, rfl⟩ := obsIdx_ix hv dvi8
  obtain rfl := ok_inj_ix ((proj_state16V_ix s (i + 8) (by omega)).symm.trans pvi8)
  obtain ⟨rfl, rfl⟩ := u64_xor_refines evin
  exact u64_xor_refines evouter

/-- **`Blake2b512::compress`** computes RFC 7693 §3.2 `Cryptix.CertiBlake2b.compress`. -/
theorem compress_refines {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLast : Bool}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::compress"
      [digest64V hd, block128V m, u64W tLo, u64W tHi, .field (if isLast then 1 else 0)]
      h r h' cs) :
    r = digest64V (compress hd m tLo tHi isLast) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.compress.lookup
    (by simp [IxVM_A.Blake2b512.compress, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.compress, List.map, List.zip, List.zipWith] at d0
  -- iv_w
  obtain ⟨_, _, _, _, div, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, eviv⟩ := obsCall0_ix div
  obtain ⟨rfl, rfl⟩ := iv_refines eviv
  -- v12
  obtain ⟨_, _, _, _, dv12, d2⟩ := obsLetBind_ix d1
  obtain ⟨_, _, _, _, _, _, _, da12, db12, ev12⟩ := obsCall2_ix dv12
  obtain ⟨p12, rfl⟩ := obsIdx_ix obs_find_head_ix da12
  obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 4 (by decide)).symm.trans p12)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db12
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev12
  -- v13
  obtain ⟨_, _, _, _, dv13, d3⟩ := obsLetBind_ix d2
  obtain ⟨_, _, _, _, _, _, _, da13, db13, ev13⟩ := obsCall2_ix dv13
  obtain ⟨p13, rfl⟩ := obsIdx_ix (by find_loc_ix) da13
  obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 5 (by decide)).symm.trans p13)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) db13
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev13
  -- f0
  obtain ⟨f0V, hf0, _, _, df0, d4⟩ := obsLetBind_ix d3
  obtain ⟨_, h_f0, _, _, _, _, dsc, sel, dbr, -⟩ := df0.matchValue_inv
  obtain ⟨rfl, heq_hf0, rfl⟩ := obsVar_ix (by find_loc_ix) dsc
  have hf0_eq : f0V = u64W (if isLast then 0xffffffffffffffff else 0) ∧ hf0 = h_f0 := by
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt
        subst mt
        exact obsGlobal_u64Zero_ix dbr
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm
    · simp only [↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · simp only [matchPattern_literal, zero_ne_one, ↓reduceIte, Except.ok.injEq,
          reduceCtorEq] at mt
      · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
        exact obsGlobal_u64Max_ix dbr
  rcases hf0_eq with ⟨rfl, rfl⟩
  obtain rfl := heq_hf0
  -- v14
  obtain ⟨_, _, _, _, dv14, d5⟩ := obsLetBind_ix d4
  obtain ⟨_, _, _, _, _, _, _, da14, db14, ev14⟩ := obsCall2_ix dv14
  obtain ⟨p14, rfl⟩ := obsIdx_ix (by find_loc_ix) da14
  obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 6 (by decide)).symm.trans p14)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix db14
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev14
  -- initial v : [U64; 16]
  obtain ⟨_, _, _, _, dvInit, d6⟩ := obsLetBind_ix d5
  obtain ⟨_, dbi, hap⟩ := dvInit.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr, daend, -⟩ := dbi.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := daend.nil_inv
  have rfl_v := Builtin.ascribe_inv hap; subst rfl_v
  obtain ⟨_, args, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, di0, b1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di1, b2, -⟩ := b1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di2, b3, -⟩ := b2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di3, b4, -⟩ := b3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di4, b5, -⟩ := b4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di5, b6, -⟩ := b5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di6, b7, -⟩ := b6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di7, b8, -⟩ := b7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di8, b9, -⟩ := b8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di9, b10, -⟩ := b9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di10, b11, -⟩ := b10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di11, b12, -⟩ := b11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di12, b13, -⟩ := b12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di13, b14, -⟩ := b13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di14, b15, -⟩ := b14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di15, b16, -⟩ := b15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := b16.nil_inv
  obtain ⟨q0, rfl⟩ := obsIdx_ix (by find_loc_ix) di0; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 0 (by decide)).symm.trans q0)
  obtain ⟨q1, rfl⟩ := obsIdx_ix (by find_loc_ix) di1; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 1 (by decide)).symm.trans q1)
  obtain ⟨q2, rfl⟩ := obsIdx_ix (by find_loc_ix) di2; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 2 (by decide)).symm.trans q2)
  obtain ⟨q3, rfl⟩ := obsIdx_ix (by find_loc_ix) di3; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 3 (by decide)).symm.trans q3)
  obtain ⟨q4, rfl⟩ := obsIdx_ix (by find_loc_ix) di4; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 4 (by decide)).symm.trans q4)
  obtain ⟨q5, rfl⟩ := obsIdx_ix (by find_loc_ix) di5; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 5 (by decide)).symm.trans q5)
  obtain ⟨q6, rfl⟩ := obsIdx_ix (by find_loc_ix) di6; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 6 (by decide)).symm.trans q6)
  obtain ⟨q7, rfl⟩ := obsIdx_ix (by find_loc_ix) di7; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 7 (by decide)).symm.trans q7)
  obtain ⟨q8, rfl⟩ := obsIdx_ix (by find_loc_ix) di8; obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 0 (by decide)).symm.trans q8)
  obtain ⟨q9, rfl⟩ := obsIdx_ix (by find_loc_ix) di9; obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 1 (by decide)).symm.trans q9)
  obtain ⟨q10, rfl⟩ := obsIdx_ix (by find_loc_ix) di10; obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 2 (by decide)).symm.trans q10)
  obtain ⟨q11, rfl⟩ := obsIdx_ix (by find_loc_ix) di11; obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 3 (by decide)).symm.trans q11)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) di12
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) di13
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) di14
  obtain ⟨q15, rfl⟩ := obsIdx_ix (by find_loc_ix) di15; obtain rfl := ok_inj_ix ((proj_digest64V_ix iv 7 (by decide)).symm.trans q15)
  -- Keep rounds opaque via `let` bindings so the kernel never unfolds 12 rounds of `mix`
  let s0 := initCompressState hd tLo tHi isLast
  let s1 := round 0 s0 m; let s2 := round 1 s1 m; let s3 := round 2 s2 m
  let s4 := round 3 s3 m; let s5 := round 4 s4 m; let s6 := round 5 s5 m
  let s7 := round 6 s6 m; let s8 := round 7 s7 m; let s9 := round 8 s8 m
  let s10 := round 9 s9 m; let s11 := round 10 s10 m; let s12 := round 11 s11 m
  change ObsExpr W [] (("v", state16V s0) :: _) _ _ _ _ _ at d6
  -- 12 rounds
  obtain ⟨_, dr0⟩ := obsRoundDirect_ix obs_find_head_ix (by find_loc_ix) d6
  change ObsExpr W [] (("v", state16V s1) :: _) _ _ _ _ _ at dr0
  obtain ⟨_, dr1⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr0
  change ObsExpr W [] (("v", state16V s2) :: _) _ _ _ _ _ at dr1
  obtain ⟨_, dr2⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr1
  change ObsExpr W [] (("v", state16V s3) :: _) _ _ _ _ _ at dr2
  obtain ⟨_, dr3⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr2
  change ObsExpr W [] (("v", state16V s4) :: _) _ _ _ _ _ at dr3
  obtain ⟨_, dr4⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr3
  change ObsExpr W [] (("v", state16V s5) :: _) _ _ _ _ _ at dr4
  obtain ⟨_, dr5⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr4
  change ObsExpr W [] (("v", state16V s6) :: _) _ _ _ _ _ at dr5
  obtain ⟨_, dr6⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr5
  change ObsExpr W [] (("v", state16V s7) :: _) _ _ _ _ _ at dr6
  obtain ⟨_, dr7⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr6
  change ObsExpr W [] (("v", state16V s8) :: _) _ _ _ _ _ at dr7
  obtain ⟨_, dr8⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr7
  change ObsExpr W [] (("v", state16V s9) :: _) _ _ _ _ _ at dr8
  obtain ⟨_, dr9⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr8
  change ObsExpr W [] (("v", state16V s10) :: _) _ _ _ _ _ at dr9
  obtain ⟨_, dr10⟩ := obsRoundDirect_ix obs_find_head_ix (by find_loc_ix) dr9
  change ObsExpr W [] (("v", state16V s11) :: _) _ _ _ _ _ at dr10
  obtain ⟨_, dr11⟩ := obsRoundPerm_ix (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head_ix (by find_loc_ix) dr10
  change ObsExpr W [] (("v", state16V s12) :: _) _ _ _ _ _ at dr11
  -- Finalize XOR array
  obtain ⟨_, fargs, rfl⟩ := dr11.array_inv
  obtain ⟨_, _, _, _, _, rfl, dfx0, fa1, -⟩ := fargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx1, fa2, -⟩ := fa1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx2, fa3, -⟩ := fa2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx3, fa4, -⟩ := fa3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx4, fa5, -⟩ := fa4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx5, fa6, -⟩ := fa5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx6, fa7, -⟩ := fa6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx7, fa8, -⟩ := fa7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := fa8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 0) (by decide) (by find_loc_ix) obs_find_head_ix dfx0
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 1) (by decide) (by find_loc_ix) obs_find_head_ix dfx1
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 2) (by decide) (by find_loc_ix) obs_find_head_ix dfx2
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 3) (by decide) (by find_loc_ix) obs_find_head_ix dfx3
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 4) (by decide) (by find_loc_ix) obs_find_head_ix dfx4
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 5) (by decide) (by find_loc_ix) obs_find_head_ix dfx5
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 6) (by decide) (by find_loc_ix) obs_find_head_ix dfx6
  obtain ⟨rfl, rfl⟩ := obsFinXor_ix (i := 7) (by decide) (by find_loc_ix) obs_find_head_ix dfx7
  have hxor_assoc : ∀ a b c : UInt64, a ^^^ (b ^^^ c) = a ^^^ b ^^^ c := fun a b c => by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_xor]
    exact (Nat.xor_assoc a.toNat b.toNat c.toNat).symm
  have hfin : compress hd m tLo tHi isLast = finalizeCompress hd s12 := rfl
  rw [hfin]
  refine ⟨?_, rfl⟩
  simp only [finalizeCompress, digest64V, hxor_assoc]
  rfl

/-- **`Blake2b512::compress_pair`** computes single-block 128-byte parent node compression. -/
theorem compress_pair_refines {initH left right : Digest64} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::compress_pair"
      [digest64V initH, digest64V left, digest64V right] h r h' cs) :
    r = digest64V (compress initH (pair64Block left right) 128 0 true) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Blake2b512.compress_pair.lookup
    (by simp [IxVM_A.Blake2b512.compress_pair, ControlLower.hasControl]) ev
  simp only [IxVM_A.Blake2b512.compress_pair, List.map, List.zip, List.zipWith] at d0
  -- let block: Block128 = [left[0..7], right[0..7]]
  obtain ⟨_, _, _, _, dblk, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, dbi1, hap1⟩ := dblk.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr1, dae1, -⟩ := dbi1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dae1.nil_inv
  have rfl_b := Builtin.ascribe_inv hap1; subst rfl_b
  obtain ⟨_, args1, rfl⟩ := darr1.array_inv
  obtain ⟨_, _, _, _, _, rfl, dl0, a1, -⟩ := args1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr0, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr1, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr2, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr3, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr4, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr5, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr6, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr7, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨pl0, rfl⟩ := obsIdx_ix (by find_loc_ix) dl0; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 0 (by decide)).symm.trans pl0)
  obtain ⟨pl1, rfl⟩ := obsIdx_ix (by find_loc_ix) dl1; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 1 (by decide)).symm.trans pl1)
  obtain ⟨pl2, rfl⟩ := obsIdx_ix (by find_loc_ix) dl2; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 2 (by decide)).symm.trans pl2)
  obtain ⟨pl3, rfl⟩ := obsIdx_ix (by find_loc_ix) dl3; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 3 (by decide)).symm.trans pl3)
  obtain ⟨pl4, rfl⟩ := obsIdx_ix (by find_loc_ix) dl4; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 4 (by decide)).symm.trans pl4)
  obtain ⟨pl5, rfl⟩ := obsIdx_ix (by find_loc_ix) dl5; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 5 (by decide)).symm.trans pl5)
  obtain ⟨pl6, rfl⟩ := obsIdx_ix (by find_loc_ix) dl6; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 6 (by decide)).symm.trans pl6)
  obtain ⟨pl7, rfl⟩ := obsIdx_ix (by find_loc_ix) dl7; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 7 (by decide)).symm.trans pl7)
  obtain ⟨pr0, rfl⟩ := obsIdx_ix (by find_loc_ix) dr0; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 0 (by decide)).symm.trans pr0)
  obtain ⟨pr1, rfl⟩ := obsIdx_ix (by find_loc_ix) dr1; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 1 (by decide)).symm.trans pr1)
  obtain ⟨pr2, rfl⟩ := obsIdx_ix (by find_loc_ix) dr2; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 2 (by decide)).symm.trans pr2)
  obtain ⟨pr3, rfl⟩ := obsIdx_ix (by find_loc_ix) dr3; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 3 (by decide)).symm.trans pr3)
  obtain ⟨pr4, rfl⟩ := obsIdx_ix (by find_loc_ix) dr4; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 4 (by decide)).symm.trans pr4)
  obtain ⟨pr5, rfl⟩ := obsIdx_ix (by find_loc_ix) dr5; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 5 (by decide)).symm.trans pr5)
  obtain ⟨pr6, rfl⟩ := obsIdx_ix (by find_loc_ix) dr6; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 6 (by decide)).symm.trans pr6)
  obtain ⟨pr7, rfl⟩ := obsIdx_ix (by find_loc_ix) dr7; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 7 (by decide)).symm.trans pr7)
  -- let t128: U64 = [BYTE_128, BYTE_0, ...]
  obtain ⟨_, _, _, _, dt128, d2⟩ := obsLetBind_ix d1
  obtain ⟨_, dbi2, hap2⟩ := dt128.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr2, dae2, -⟩ := dbi2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dae2.nil_inv
  have rfl_t := Builtin.ascribe_inv hap2; subst rfl_t
  obtain ⟨_, args2, rfl⟩ := darr2.array_inv
  obtain ⟨_, _, _, _, _, rfl, db0, t1, -⟩ := args2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db1, t2, -⟩ := t1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db2, t3, -⟩ := t2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db3, t4, -⟩ := t3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db4, t5, -⟩ := t4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db5, t6, -⟩ := t5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db6, t7, -⟩ := t6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, db7, t8, -⟩ := t7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := t8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix u8Byte128_const_ix db0
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db1
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db2
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db3
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db4
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db5
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db6
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix db7
  -- compress(init_h, block, t128, UInt64::ZERO, 1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    dc0, dc1, dc2, dc3, dc4, evc⟩ := obsCall5_ix d2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dc0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc_ix) dc1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dc2
  obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix dc3
  obtain ⟨rfl, rfl, -⟩ := dc4.literal_inv
  have ht128 : (.tuple [bv64 128, bv64 0, bv64 0, bv64 0,
      bv64 0, bv64 0, bv64 0, bv64 0] : SourceValue F) = u64W 128 :=
    u64W_const 128 128 0 0 0 0 0 0 0 (by decide)
  rw [ht128] at evc
  exact compress_refines (m := pair64Block left right) (isLast := true) evc

end IxVM.Refinement.Ingress
