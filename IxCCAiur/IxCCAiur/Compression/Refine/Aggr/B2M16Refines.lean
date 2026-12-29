import IxCCAiur.Compression.Refine.Aggr.Blake2b512Refines
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib
import IxCCAiur.IxVM.B2M16Linear
import Ix.Cert.MultiStarkSource.Blake3KeyedLoop
import Ix.Cert.MultiStarkSource.Sample
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # Full 64-byte `B2M16` and `Aggregation` parser refinement (`Refine.Aggr.B2M16Refines`)

Refines all `B2M16::*` and 64-byte `Aggregation` primitives in `MultiStarkSource.Aggregate.W`:

* `pack7_refines`, `address64_eq_tail_refines`, `address64_eq_refines`
* `pack_digest_refines`, `digest64_to_addr_refines`
* `leaf_init_refines`, `node_init_nonroot_refines`, `node_init_root_refines`
* `take_word8_refines`, `take_words4_refines`, `take_block128_refines`,
  `take_chunk_blocks_refines`, `compress_chunk_blocks_refines`
* `merge_stack_refines`, `fold_stack_refines`, `hash_chunks_refines`
* **Headlines:** `hash_b2m16_refines`, `pack_hash_b2m16_spec`, `bytes_to_addr_b2m16_refines`
* **64-byte `Aggregation` stream & parser refinements:** `read_byte_refines64`,
  `to_field_refines64`, `read_32_refines`, `read_address64_refines`,
  `get_opt_address64_refines`, `parse_check_env64_refines`,
  `assert_same_context_base64_refines`

Zero direct `IxVM_A*` / `IxVM_A_Refinement*` imports (`Scripts/CheckTcbDisjointness.lean`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace Refine.Aggr.B2M16

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (source)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_cons_inv stream_nil_inv stream_mono)
open MultiStarkSource.Aggregate.Keyed (u64_isZero_k u64_wrappingSucc_k fields_isZero_k')
open Cryptix.CertiBlake2b (Digest64 Block byteOrZero word64 bytesBlock initState512
  compress addCounter chainBlocks hashBlocksFrom hashWithInit hashWithSaltPersonal
  DomainTag)
open Cryptix.B2M16 (chunkSize chunkCount chunkLen leafSalt nodeSalt hashLeaf hashNode root)
open IxCCAiur.IxVM.B2M16Linear (b2m16NodeTree b2m16NodeTree_one b2m16NodeTree_split_lt64
  root_eq_b2m16NodeTree BinStackRep StackRep64 StackRep64_finalize finalizeStack64D
  leafInit64Nat leafInit64Nat_eq nodeInit64Nat nodeInit64Nat_eq digest64WordsOfDigest
  Digest64Words)
open IxVM.Refinement.Ingress (bv u64v u64v_eq u64b u64b_0 u64b_1 u64b_2 u64b_3 u64b_4 u64b_5
  u64b_6 u64b_7 byte_lt ok_inj binop_add binop_sub binop_mul obs_find_head obs_find_tail)
open Refine.Aggr.Blake2b512 (u8_toField_w u8_xor_w u64OfBytes u64OfBytes_toNat u64W_ofBytes
  lo32_refines hi32_refines u64_xor_refines compress_refines compress_pair_refines)
open StarkWire AggregatePure
open WireBridge (ofBytes)

local macro "find_loc" : tactic =>
  `(tactic| first | rfl | repeat (first | exact obs_find_head | apply obs_find_tail (by decide)))

/-! ## `B2M16::pack7`, `B2M16::address64_eq_tail`, and `B2M16::address64_eq` -/

/-- Little-endian 7-byte integer packing (`< 256^7 = 2^56 < Goldilocks.p`). -/
def pack7Nat (b0 b1 b2 b3 b4 b5 b6 : UInt8) : Nat :=
  ((((((b6.toNat * 256 + b5.toNat) * 256 + b4.toNat) * 256 + b3.toNat) * 256 +
    b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat)

theorem pack7Nat_lt (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    pack7Nat b0 b1 b2 b3 b4 b5 b6 < 18446744069414584321 := by
  unfold pack7Nat
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt; have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  omega

private theorem natCast_inj_f {a b : Nat} (ha : a < 18446744069414584321)
    (hb : b < 18446744069414584321) (h : (a : F) = (b : F)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

theorem pack7Nat_inj {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : UInt8}
    (h : ((pack7Nat a0 a1 a2 a3 a4 a5 a6 : Nat) : F) =
         ((pack7Nat b0 b1 b2 b3 b4 b5 b6 : Nat) : F)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  have hnat : pack7Nat a0 a1 a2 a3 a4 a5 a6 = pack7Nat b0 b1 b2 b3 b4 b5 b6 := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (pack7Nat_lt _ _ _ _ _ _ _),
         ZMod.val_natCast_of_lt (pack7Nat_lt _ _ _ _ _ _ _)] at hv
  unfold pack7Nat at hnat
  have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt
  have ha3 := a3.toNat_lt; have ha4 := a4.toNat_lt; have ha5 := a5.toNat_lt
  have ha6 := a6.toNat_lt
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
  have hb3 := b3.toNat_lt; have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt
  have hb6 := b6.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega)⟩

theorem pack7_refines {b0 b1 b2 b3 b4 b5 b6 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::pack7" [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6] h r h' cs) :
    r = .field ((pack7Nat b0 b1 b2 b3 b4 b5 b6 : Nat) : F) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e6, m6, e5, a5, m5, e4, a4, m4, e3, a3, m3, e2, a2, m2, e1, a1, m1, e0, a0, -⟩ :=
    «B2M16::pack7».obs ev
  obtain ⟨rfl, rfl⟩ := u8_toField_w e6; obtain rfl := binop_mul m6
  obtain ⟨rfl, rfl⟩ := u8_toField_w e5; obtain rfl := binop_add a5; obtain rfl := binop_mul m5
  obtain ⟨rfl, rfl⟩ := u8_toField_w e4; obtain rfl := binop_add a4; obtain rfl := binop_mul m4
  obtain ⟨rfl, rfl⟩ := u8_toField_w e3; obtain rfl := binop_add a3; obtain rfl := binop_mul m3
  obtain ⟨rfl, rfl⟩ := u8_toField_w e2; obtain rfl := binop_add a2; obtain rfl := binop_mul m2
  obtain ⟨rfl, rfl⟩ := u8_toField_w e1; obtain rfl := binop_add a1; obtain rfl := binop_mul m1
  obtain ⟨rfl, rfl⟩ := u8_toField_w e0; obtain rfl := binop_add a0
  refine ⟨?_, rfl⟩
  simp only [pack7Nat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem obsVar_w {locals : Environment F Nat} {name : String} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W [] locals (.var name) h r h' cs) : r = v ∧ h' = h := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨(Prod.mk.inj (Option.some.inj (l.symm.trans hl))).2, rfl⟩

private theorem obsIdxAddr_w {locals : Environment F Nat} {name : String} {a : Addr64}
    {i : Nat} (hi : i < 64) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, addr64V a))
    (d : ObsExpr W [] locals (.index (.var name) i) h r h' cs) :
    r = bv a[i] ∧ h' = h := by
  obtain ⟨_, dv, hpr⟩ := d.index_inv
  obtain ⟨rfl, rfl⟩ := obsVar_w hl dv
  exact ⟨ok_inj ((projectValue_addr64V a i hi).symm.trans hpr) |>.symm, rfl⟩

private theorem obsCallPack7_inv {locals : Environment F Nat} {name : String} {a : Addr64}
    {k : Nat} (hk : k + 6 < 64) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == name) = some (name, addr64V a))
    (d : ObsExpr W [] locals
      (.call "B2M16::pack7" (some [])
        [.index (.var name) k, .index (.var name) (k + 1), .index (.var name) (k + 2),
         .index (.var name) (k + 3), .index (.var name) (k + 4), .index (.var name) (k + 5),
         .index (.var name) (k + 6)]) h r h' cs) :
    r = .field ((pack7Nat (a[k]'(by omega)) (a[k + 1]'(by omega)) (a[k + 2]'(by omega))
      (a[k + 3]'(by omega)) (a[k + 4]'(by omega)) (a[k + 5]'(by omega)) (a[k + 6]'(by omega)) : Nat) : F) ∧
      h' = h := by
  obtain ⟨_, _, _, _, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a7.nil_inv
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d0
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d1
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d2
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d3
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d4
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d5
  obtain ⟨rfl, rfl⟩ := obsIdxAddr_w (by omega) hl d6
  exact pack7_refines evf

private theorem obsPack7Match_inv {locals : Environment F Nat} {a b : Addr64}
    {k : Nat} (hk : k + 6 < 64) {yes : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ha : locals.find? (·.1 == "av") = some ("av", addr64V a))
    (hb : locals.find? (·.1 == "bv") = some ("bv", addr64V b))
    (d : ObsExpr W [] locals
      (.matchValue
        (.binary .sub
          (.call "B2M16::pack7" (some [])
            [.index (.var "av") k, .index (.var "av") (k + 1), .index (.var "av") (k + 2),
             .index (.var "av") (k + 3), .index (.var "av") (k + 4), .index (.var "av") (k + 5),
             .index (.var "av") (k + 6)])
          (.call "B2M16::pack7" (some [])
            [.index (.var "bv") k, .index (.var "bv") (k + 1), .index (.var "bv") (k + 2),
             .index (.var "bv") (k + 3), .index (.var "bv") (k + 4), .index (.var "bv") (k + 5),
             .index (.var "bv") (k + 6)]))
        [(.literal 0, yes), (.wildcard, .literal 0)]) h r h' cs) :
    ((a[k]'(by omega) = b[k]'(by omega) ∧ a[k + 1]'(by omega) = b[k + 1]'(by omega) ∧
      a[k + 2]'(by omega) = b[k + 2]'(by omega) ∧ a[k + 3]'(by omega) = b[k + 3]'(by omega) ∧
      a[k + 4]'(by omega) = b[k + 4]'(by omega) ∧ a[k + 5]'(by omega) = b[k + 5]'(by omega) ∧
      a[k + 6]'(by omega) = b[k + 6]'(by omega)) ∧
      ∃ c', ObsExpr W [] locals yes h r h' c') ∨
    (¬ (a[k]'(by omega) = b[k]'(by omega) ∧ a[k + 1]'(by omega) = b[k + 1]'(by omega) ∧
        a[k + 2]'(by omega) = b[k + 2]'(by omega) ∧ a[k + 3]'(by omega) = b[k + 3]'(by omega) ∧
        a[k + 4]'(by omega) = b[k + 4]'(by omega) ∧ a[k + 5]'(by omega) = b[k + 5]'(by omega) ∧
        a[k + 6]'(by omega) = b[k + 6]'(by omega)) ∧ r = .field 0 ∧ h' = h) := by
  obtain ⟨sv, _, bs, _, _, c2, dsc, sel, dbr, -⟩ := d.matchValue_inv
  obtain ⟨_, _, _, _, _, dpa, dpb, opsub, -⟩ := dsc.binary_inv
  obtain ⟨rfl, rfl⟩ := obsCallPack7_inv hk ha dpa
  obtain ⟨rfl, rfl⟩ := obsCallPack7_inv hk hb dpb
  obtain rfl := binop_sub opsub
  rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
  · simp only [matchPattern_literal] at mt
    split at mt
    · rename_i heq
      cases mt
      have hdiff : ((pack7Nat (a[k]'(by omega)) (a[k + 1]'(by omega)) (a[k + 2]'(by omega))
          (a[k + 3]'(by omega)) (a[k + 4]'(by omega)) (a[k + 5]'(by omega)) (a[k + 6]'(by omega)) : Nat) : F) =
          ((pack7Nat (b[k]'(by omega)) (b[k + 1]'(by omega)) (b[k + 2]'(by omega))
          (b[k + 3]'(by omega)) (b[k + 4]'(by omega)) (b[k + 5]'(by omega)) (b[k + 6]'(by omega)) : Nat) : F) :=
        sub_eq_zero.mp heq.symm
      exact .inl ⟨pack7Nat_inj hdiff, c2, dbr⟩
    · cases mt
  · simp only [matchPattern_literal] at nm
    split at nm
    · cases nm
    · rename_i hne
      rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
      · simp only [matchPattern_wildcard, Except.ok.injEq, Option.some.injEq] at mt2
        subst mt2
        obtain ⟨rfl, rfl, -⟩ := dbr.literal_inv
        refine .inr ⟨?_, rfl, rfl⟩
        rintro ⟨e0, e1, e2, e3, e4, e5, e6⟩
        apply hne
        simp [e0, e1, e2, e3, e4, e5, e6]
      · simp [matchPattern_wildcard] at nm2

theorem address64_eq_tail_refines {a b : Addr64} {va vb r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAddr64 h a va) (hb : RepAddr64 h b vb)
    (ev : ObsFn W "B2M16::address64_eq_tail" [va, vb] h r h' cs) :
    r = .field (if ∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i] then 1 else 0) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.B2M16.address64_eq_tail.lookup
    (by simp [MultiStarkSource.Aggregate.B2M16.address64_eq_tail, ControlLower.hasControl]) ev
  simp only [MultiStarkSource.Aggregate.B2M16.address64_eq_tail] at d0
  obtain ⟨_, _, _, _, _, dl1, mt1, d1, -⟩ := d0.letValue_inv
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨_, dv1, ld1⟩ := dl1.load_inv
  obtain ⟨rfl, rfl⟩ := obsVar_w (by find_loc) dv1
  obtain rfl := ok_inj (ha.load.symm.trans ld1)
  obtain ⟨_, _, _, _, _, dl2, mt2, d2, -⟩ := d1.letValue_inv
  obtain rfl := matchPattern_bind_inv mt2
  obtain ⟨_, dv2, ld2⟩ := dl2.load_inv
  obtain ⟨rfl, rfl⟩ := obsVar_w (by find_loc) dv2
  obtain rfl := ok_inj (hb.load.symm.trans ld2)
  have fail : ∀ {hm : Heap F} {k : Nat} (hk : k + 6 < 64) (hk1 : 1 ≤ k),
      ¬ (a[k]'(by omega) = b[k]'(by omega) ∧ a[k + 1]'(by omega) = b[k + 1]'(by omega) ∧
         a[k + 2]'(by omega) = b[k + 2]'(by omega) ∧ a[k + 3]'(by omega) = b[k + 3]'(by omega) ∧
         a[k + 4]'(by omega) = b[k + 4]'(by omega) ∧ a[k + 5]'(by omega) = b[k + 5]'(by omega) ∧
         a[k + 6]'(by omega) = b[k + 6]'(by omega)) →
      r = .field 0 → h' = hm →
      r = .field (if ∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i] then 1 else 0) ∧ h' = hm := by
    intro hm k hk hk1 hne hr hh
    have hnot : ¬ ∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i] := fun hall =>
      hne ⟨hall k (by omega) hk1, hall (k + 1) (by omega) (by omega),
           hall (k + 2) (by omega) (by omega), hall (k + 3) (by omega) (by omega),
           hall (k + 4) (by omega) (by omega), hall (k + 5) (by omega) (by omega),
           hall (k + 6) (by omega) (by omega)⟩
    exact ⟨by simp only [hnot, ↓reduceIte, hr], hh⟩
  rcases obsPack7Match_inv (k := 1) (by decide) (by find_loc) (by find_loc) d2 with ⟨g1, _, d3⟩ | ⟨hne, hr, hh⟩
  · rcases obsPack7Match_inv (k := 8) (by decide) (by find_loc) (by find_loc) d3 with ⟨g2, _, d4⟩ | ⟨hne, hr, hh⟩
    · rcases obsPack7Match_inv (k := 15) (by decide) (by find_loc) (by find_loc) d4 with ⟨g3, _, d5⟩ | ⟨hne, hr, hh⟩
      · rcases obsPack7Match_inv (k := 22) (by decide) (by find_loc) (by find_loc) d5 with ⟨g4, _, d6⟩ | ⟨hne, hr, hh⟩
        · rcases obsPack7Match_inv (k := 29) (by decide) (by find_loc) (by find_loc) d6 with ⟨g5, _, d7⟩ | ⟨hne, hr, hh⟩
          · rcases obsPack7Match_inv (k := 36) (by decide) (by find_loc) (by find_loc) d7 with ⟨g6, _, d8⟩ | ⟨hne, hr, hh⟩
            · rcases obsPack7Match_inv (k := 43) (by decide) (by find_loc) (by find_loc) d8 with ⟨g7, _, d9⟩ | ⟨hne, hr, hh⟩
              · rcases obsPack7Match_inv (k := 50) (by decide) (by find_loc) (by find_loc) d9 with ⟨g8, _, d10⟩ | ⟨hne, hr, hh⟩
                · rcases obsPack7Match_inv (k := 57) (by decide) (by find_loc) (by find_loc) d10 with ⟨g9, _, d11⟩ | ⟨hne, hr, hh⟩
                  · obtain ⟨rfl, rfl, -⟩ := d11.literal_inv
                    have hall : ∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i] := by
                      intro i hi h1
                      interval_cases i
                      all_goals first
                        | exact g1.1 | exact g1.2.1 | exact g1.2.2.1 | exact g1.2.2.2.1
                        | exact g1.2.2.2.2.1 | exact g1.2.2.2.2.2.1 | exact g1.2.2.2.2.2.2
                        | exact g2.1 | exact g2.2.1 | exact g2.2.2.1 | exact g2.2.2.2.1
                        | exact g2.2.2.2.2.1 | exact g2.2.2.2.2.2.1 | exact g2.2.2.2.2.2.2
                        | exact g3.1 | exact g3.2.1 | exact g3.2.2.1 | exact g3.2.2.2.1
                        | exact g3.2.2.2.2.1 | exact g3.2.2.2.2.2.1 | exact g3.2.2.2.2.2.2
                        | exact g4.1 | exact g4.2.1 | exact g4.2.2.1 | exact g4.2.2.2.1
                        | exact g4.2.2.2.2.1 | exact g4.2.2.2.2.2.1 | exact g4.2.2.2.2.2.2
                        | exact g5.1 | exact g5.2.1 | exact g5.2.2.1 | exact g5.2.2.2.1
                        | exact g5.2.2.2.2.1 | exact g5.2.2.2.2.2.1 | exact g5.2.2.2.2.2.2
                        | exact g6.1 | exact g6.2.1 | exact g6.2.2.1 | exact g6.2.2.2.1
                        | exact g6.2.2.2.2.1 | exact g6.2.2.2.2.2.1 | exact g6.2.2.2.2.2.2
                        | exact g7.1 | exact g7.2.1 | exact g7.2.2.1 | exact g7.2.2.2.1
                        | exact g7.2.2.2.2.1 | exact g7.2.2.2.2.2.1 | exact g7.2.2.2.2.2.2
                        | exact g8.1 | exact g8.2.1 | exact g8.2.2.1 | exact g8.2.2.2.1
                        | exact g8.2.2.2.2.1 | exact g8.2.2.2.2.2.1 | exact g8.2.2.2.2.2.2
                        | exact g9.1 | exact g9.2.1 | exact g9.2.2.1 | exact g9.2.2.2.1
                        | exact g9.2.2.2.2.1 | exact g9.2.2.2.2.2.1 | exact g9.2.2.2.2.2.2
                    have htrue : (∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i]) = True :=
                      propext (iff_true_intro hall)
                    exact ⟨by simp only [htrue, ↓reduceIte], rfl⟩
                  · exact fail (k := 57) (by decide) (by decide) hne hr hh
                · exact fail (k := 50) (by decide) (by decide) hne hr hh
              · exact fail (k := 43) (by decide) (by decide) hne hr hh
            · exact fail (k := 36) (by decide) (by decide) hne hr hh
          · exact fail (k := 29) (by decide) (by decide) hne hr hh
        · exact fail (k := 22) (by decide) (by decide) hne hr hh
      · exact fail (k := 15) (by decide) (by decide) hne hr hh
    · exact fail (k := 8) (by decide) (by decide) hne hr hh
  · exact fail (k := 1) (by decide) (by decide) hne hr hh

/-- **`B2M16::address64_eq`** decides exact 64-byte equality on `RepAddr64` values; no allocation. -/
theorem address64_eq_refines {a b : Addr64} {va vb r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAddr64 h a va) (hb : RepAddr64 h b vb)
    (ev : ObsFn W "B2M16::address64_eq" [va, vb] h r h' cs) :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  rcases «B2M16::address64_eq».obs ev with
    ⟨_, _, _, _, _, _, _, _, _, _, _, lda, ldb, pa0, ev0, pb0, ev1, opsub, evtail, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, lda, ldb, pa0, ev0, pb0, ev1, opsub, hne, rfl, rfl, -⟩
  · obtain rfl := ok_inj (ha.load.symm.trans lda)
    obtain rfl := ok_inj (hb.load.symm.trans ldb)
    obtain rfl := ok_inj ((projectValue_addr64V a 0 (by decide)).symm.trans pa0)
    obtain rfl := ok_inj ((projectValue_addr64V b 0 (by decide)).symm.trans pb0)
    obtain ⟨rfl, rfl⟩ := u8_toField_w ev0
    obtain ⟨rfl, rfl⟩ := u8_toField_w ev1
    have h0f : ((a[0].toNat : Nat) : F) = ((b[0].toNat : Nat) : F) :=
      sub_eq_zero.mp (Value.field.inj (binop_sub opsub).symm)
    have h0 : a[0] = b[0] :=
      UInt8.toNat_inj.mp (IxVM.Refinement.Ingress.natCast_byte_inj (byte_lt _) (byte_lt _) h0f)
    obtain ⟨hr, rfl⟩ := address64_eq_tail_refines ha hb evtail
    refine ⟨?_, rfl⟩
    rw [hr]
    by_cases hab : a = b
    · subst hab; simp
    · have hnot : ¬ ∀ i (hi : i < 64), 1 ≤ i → a[i] = b[i] := by
        intro hall
        apply hab
        apply Vector.ext
        intro i hi
        cases i with
        | zero => exact h0
        | succ j => exact hall (j + 1) hi (by omega)
      simp [hab, hnot]
  · obtain rfl := ok_inj (ha.load.symm.trans lda)
    obtain rfl := ok_inj (hb.load.symm.trans ldb)
    obtain rfl := ok_inj ((projectValue_addr64V a 0 (by decide)).symm.trans pa0)
    obtain rfl := ok_inj ((projectValue_addr64V b 0 (by decide)).symm.trans pb0)
    obtain ⟨rfl, rfl⟩ := u8_toField_w ev0
    obtain ⟨rfl, rfl⟩ := u8_toField_w ev1
    obtain rfl := binop_sub opsub
    have hab : a ≠ b := by
      rintro rfl
      exact hne (by simp)
    exact ⟨by simp [hab], rfl⟩

/-! ## `B2M16::pack_digest` and `B2M16::digest64_to_addr` -/

private theorem proj_digest64V (d : Digest64) (i : Nat) (hi : i < 8) :
    projectValue (digest64V d) i =
      .ok (u64W (#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7][i]'hi)) := by
  interval_cases i <;> rfl

private theorem proj_u64W_local {w : UInt64} {i : Nat} (hi : i < 8) :
    projectValue (u64W w) i = .ok (bv (u64b w i)) := by
  interval_cases i <;> rfl

/-- **`B2M16::pack_digest`** packs bytes `0..31` of a `Digest64` as eight LE `u32` fields. -/
theorem pack_digest_refines {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::pack_digest" [digest64V d] h r h' cs) :
    r = wordsV (packDigest (digest64Prefix32 d)) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl,
    p0l, e0l, p0h, e0h, p1l, e1l, p1h, e1h, p2l, e2l, p2h, e2h, p3l, e3l, p3h, e3h,
    rfl, -⟩ := «B2M16::pack_digest».obs ev
  obtain rfl := ok_inj ((proj_digest64V d 0 (by decide)).symm.trans p0l)
  obtain rfl := ok_inj ((proj_digest64V d 0 (by decide)).symm.trans p0h)
  obtain rfl := ok_inj ((proj_digest64V d 1 (by decide)).symm.trans p1l)
  obtain rfl := ok_inj ((proj_digest64V d 1 (by decide)).symm.trans p1h)
  obtain rfl := ok_inj ((proj_digest64V d 2 (by decide)).symm.trans p2l)
  obtain rfl := ok_inj ((proj_digest64V d 2 (by decide)).symm.trans p2h)
  obtain rfl := ok_inj ((proj_digest64V d 3 (by decide)).symm.trans p3l)
  obtain rfl := ok_inj ((proj_digest64V d 3 (by decide)).symm.trans p3h)
  obtain ⟨rfl, rfl⟩ := lo32_refines e0l; obtain ⟨rfl, rfl⟩ := hi32_refines e0h
  obtain ⟨rfl, rfl⟩ := lo32_refines e1l; obtain ⟨rfl, rfl⟩ := hi32_refines e1h
  obtain ⟨rfl, rfl⟩ := lo32_refines e2l; obtain ⟨rfl, rfl⟩ := hi32_refines e2h
  obtain ⟨rfl, rfl⟩ := lo32_refines e3l; obtain ⟨rfl, rfl⟩ := hi32_refines e3h
  exact ⟨rfl, rfl⟩

private theorem u64b_eq_u64Byte (w : UInt64) (i : Nat) (hi : i < 8) :
    u64b w i = u64Byte w i := by
  apply UInt8.toNat_inj.mp
  have hmod : ∀ (k : Nat), k < 8 → (8 * k).toUInt64.toNat % 64 = 8 * k := by
    intro k hk; interval_cases k <;> decide
  simp only [u64Byte, UInt64.toUInt8_toNat, UInt64.toNat_shiftRight, hmod i hi,
    Nat.shiftRight_eq_div_pow]
  interval_cases i
  · simp [u64b_0]
  · simp [u64b_1]
  · simp [u64b_2]
  · simp [u64b_3]
  · simp [u64b_4]
  · simp [u64b_5]
  · simp [u64b_6]
  · simp [u64b_7]

private theorem u64b_eq_u64Byte0 (w : UInt64) : u64b w 0 = u64Byte w 0 := u64b_eq_u64Byte w 0 (by decide)
private theorem u64b_eq_u64Byte1 (w : UInt64) : u64b w 1 = u64Byte w 1 := u64b_eq_u64Byte w 1 (by decide)
private theorem u64b_eq_u64Byte2 (w : UInt64) : u64b w 2 = u64Byte w 2 := u64b_eq_u64Byte w 2 (by decide)
private theorem u64b_eq_u64Byte3 (w : UInt64) : u64b w 3 = u64Byte w 3 := u64b_eq_u64Byte w 3 (by decide)
private theorem u64b_eq_u64Byte4 (w : UInt64) : u64b w 4 = u64Byte w 4 := u64b_eq_u64Byte w 4 (by decide)
private theorem u64b_eq_u64Byte5 (w : UInt64) : u64b w 5 = u64Byte w 5 := u64b_eq_u64Byte w 5 (by decide)
private theorem u64b_eq_u64Byte6 (w : UInt64) : u64b w 6 = u64Byte w 6 := u64b_eq_u64Byte w 6 (by decide)
private theorem u64b_eq_u64Byte7 (w : UInt64) : u64b w 7 = u64Byte w 7 := u64b_eq_u64Byte w 7 (by decide)

/-- **`B2M16::digest64_to_addr`** lays out `d : Digest64` into a heap-allocated `Addr64`. -/
theorem digest64_to_addr_refines {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::digest64_to_addr" [digest64V d] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (digest64ToAddr64 d) r := by
  obtain ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    pw0, pw1, pw2, pw3, pw4, pw5, pw6, pw7, hr, hh,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31,
    q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47,
    q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, -⟩ :=
    «B2M16::digest64_to_addr».obs ev
  obtain rfl := ok_inj ((proj_digest64V d 0 (by decide)).symm.trans pw0)
  obtain rfl := ok_inj ((proj_digest64V d 1 (by decide)).symm.trans pw1)
  obtain rfl := ok_inj ((proj_digest64V d 2 (by decide)).symm.trans pw2)
  obtain rfl := ok_inj ((proj_digest64V d 3 (by decide)).symm.trans pw3)
  obtain rfl := ok_inj ((proj_digest64V d 4 (by decide)).symm.trans pw4)
  obtain rfl := ok_inj ((proj_digest64V d 5 (by decide)).symm.trans pw5)
  obtain rfl := ok_inj ((proj_digest64V d 6 (by decide)).symm.trans pw6)
  obtain rfl := ok_inj ((proj_digest64V d 7 (by decide)).symm.trans pw7)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q0)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q1)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q2)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q3)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q4)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q5)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q6)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w0) (by decide)).symm.trans q7)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q8)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q9)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q10)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q11)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q12)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q13)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q14)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w1) (by decide)).symm.trans q15)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q16)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q17)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q18)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q19)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q20)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q21)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q22)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w2) (by decide)).symm.trans q23)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q24)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q25)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q26)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q27)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q28)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q29)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q30)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w3) (by decide)).symm.trans q31)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q32)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q33)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q34)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q35)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q36)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q37)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q38)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w4) (by decide)).symm.trans q39)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q40)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q41)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q42)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q43)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q44)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q45)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q46)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w5) (by decide)).symm.trans q47)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q48)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q49)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q50)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q51)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q52)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q53)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q54)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w6) (by decide)).symm.trans q55)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q56)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q57)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q58)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q59)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q60)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q61)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q62)
  obtain rfl := ok_inj ((proj_u64W_local (w := d.w7) (by decide)).symm.trans q63)
  subst hh hr
  have hval : Value.tuple
      [bv (u64b d.w0 0), bv (u64b d.w0 1), bv (u64b d.w0 2), bv (u64b d.w0 3),
       bv (u64b d.w0 4), bv (u64b d.w0 5), bv (u64b d.w0 6), bv (u64b d.w0 7),
       bv (u64b d.w1 0), bv (u64b d.w1 1), bv (u64b d.w1 2), bv (u64b d.w1 3),
       bv (u64b d.w1 4), bv (u64b d.w1 5), bv (u64b d.w1 6), bv (u64b d.w1 7),
       bv (u64b d.w2 0), bv (u64b d.w2 1), bv (u64b d.w2 2), bv (u64b d.w2 3),
       bv (u64b d.w2 4), bv (u64b d.w2 5), bv (u64b d.w2 6), bv (u64b d.w2 7),
       bv (u64b d.w3 0), bv (u64b d.w3 1), bv (u64b d.w3 2), bv (u64b d.w3 3),
       bv (u64b d.w3 4), bv (u64b d.w3 5), bv (u64b d.w3 6), bv (u64b d.w3 7),
       bv (u64b d.w4 0), bv (u64b d.w4 1), bv (u64b d.w4 2), bv (u64b d.w4 3),
       bv (u64b d.w4 4), bv (u64b d.w4 5), bv (u64b d.w4 6), bv (u64b d.w4 7),
       bv (u64b d.w5 0), bv (u64b d.w5 1), bv (u64b d.w5 2), bv (u64b d.w5 3),
       bv (u64b d.w5 4), bv (u64b d.w5 5), bv (u64b d.w5 6), bv (u64b d.w5 7),
       bv (u64b d.w6 0), bv (u64b d.w6 1), bv (u64b d.w6 2), bv (u64b d.w6 3),
       bv (u64b d.w6 4), bv (u64b d.w6 5), bv (u64b d.w6 6), bv (u64b d.w6 7),
       bv (u64b d.w7 0), bv (u64b d.w7 1), bv (u64b d.w7 2), bv (u64b d.w7 3),
       bv (u64b d.w7 4), bv (u64b d.w7 5), bv (u64b d.w7 6), bv (u64b d.w7 7)] =
      addr64V (digest64ToAddr64 d) := by
    simp only [addr64V, Value.tuple.injEq]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi64 : i < 64 := by simp at hi2; exact hi2
      simp only [List.getElem_map, Vector.getElem_toList, digest64ToAddr64, Vector.getElem_ofFn]
      interval_cases i <;>
        exact congrArg bv (u64b_eq_u64Byte _ _ (by decide))
  refine ⟨Heap.Extends.snoc _ _, h.length, ?_, ?_⟩
  · simp only [Value.type, bv, addr64Ty, List.replicate]
  · rw [List.getElem?_concat_length]
    exact congrArg some hval

/-! ## `B2M16::{leaf_init, node_init_nonroot, node_init_root}` -/

private theorem u64W_const (w : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h : Refine.Aggr.Blake2b512.u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7 = w) :
    (.tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] : SourceValue F) = u64W w := by
  rw [← h, u64W_ofBytes]

private theorem digest64_eq_of_words {d₁ d₂ : Digest64}
    (h : digest64WordsOfDigest d₁ = digest64WordsOfDigest d₂) : d₁ = d₂ := by
  cases d₁; cases d₂
  simp only [digest64WordsOfDigest, Digest64Words.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact congr (congr (congr (congr (congr (congr (congr (congrArg Digest64.mk
    (UInt64.toNat_inj.mp h0)) (UInt64.toNat_inj.mp h1)) (UInt64.toNat_inj.mp h2))
    (UInt64.toNat_inj.mp h3)) (UInt64.toNat_inj.mp h4)) (UInt64.toNat_inj.mp h5))
    (UInt64.toNat_inj.mp h6)) (UInt64.toNat_inj.mp h7)

private theorem u64W_iv0 :
    (.tuple [.field 72, .field 201, .field 189, .field 242, .field 103, .field 230, .field 9, .field 106] : SourceValue F) =
      u64W (0x6a09e667f2bdc948 : UInt64) :=
  u64W_const _ 72 201 189 242 103 230 9 106 (by decide)

private theorem u64W_iv1 :
    (.tuple [.field 59, .field 167, .field 202, .field 132, .field 133, .field 174, .field 103, .field 187] : SourceValue F) =
      u64W (0xbb67ae8584caa73b : UInt64) :=
  u64W_const _ 59 167 202 132 133 174 103 187 (by decide)

private theorem u64W_iv2 :
    (.tuple [.field 43, .field 248, .field 148, .field 254, .field 114, .field 243, .field 110, .field 60] : SourceValue F) =
      u64W (0x3c6ef372fe94f82b : UInt64) :=
  u64W_const _ 43 248 148 254 114 243 110 60 (by decide)

private theorem u64W_iv3 :
    (.tuple [.field 241, .field 54, .field 29, .field 95, .field 58, .field 245, .field 79, .field 165] : SourceValue F) =
      u64W (0xa54ff53a5f1d36f1 : UInt64) :=
  u64W_const _ 241 54 29 95 58 245 79 165 (by decide)

private theorem u64W_iv4_nr :
    (.tuple [.field 209, .field 130, .field 230, .field 173, .field 127, .field 82, .field 14, .field 81] : SourceValue F) =
      u64W (0x510e527fade682d1 : UInt64) :=
  u64W_const _ 209 130 230 173 127 82 14 81 (by decide)

private theorem u64W_iv4_r :
    (.tuple [.field 208, .field 130, .field 230, .field 173, .field 127, .field 82, .field 14, .field 81] : SourceValue F) =
      u64W (0x510e527fade682d0 : UInt64) :=
  u64W_const _ 208 130 230 173 127 82 14 81 (by decide)

private theorem u64W_iv5 :
    (.tuple [.field 31, .field 108, .field 62, .field 43, .field 140, .field 104, .field 5, .field 155] : SourceValue F) =
      u64W (0x9b05688c2b3e6c1f : UInt64) :=
  u64W_const _ 31 108 62 43 140 104 5 155 (by decide)

private theorem u64W_node6 :
    (.tuple [.field 2, .field 197, .field 110, .field 153, .field 153, .field 180, .field 172, .field 113] : SourceValue F) =
      u64W (0x71acb499996ec502 : UInt64) :=
  u64W_const _ 2 197 110 153 153 180 172 113 (by decide)

private theorem u64W_node7 :
    (.tuple [.field 22, .field 69, .field 27, .field 60, .field 111, .field 252, .field 224, .field 91] : SourceValue F) =
      u64W (0x5be0fc6f3c1b4516 : UInt64) :=
  u64W_const _ 22 69 27 60 111 252 224 91 (by decide)

private theorem u64W_leaf6 :
    (.tuple [.field 2, .field 197, .field 110, .field 153, .field 153, .field 180, .field 172, .field 115] : SourceValue F) =
      u64W (0x73acb499996ec502 : UInt64) :=
  u64W_const _ 2 197 110 153 153 180 172 115 (by decide)

private theorem u64W_leaf7 :
    (.tuple [.field 28, .field 64, .field 24, .field 60, .field 111, .field 252, .field 224, .field 91] : SourceValue F) =
      u64W (0x5be0fc6f3c18401c : UInt64) :=
  u64W_const _ 28 64 24 60 111 252 224 91 (by decide)

theorem node_init_nonroot_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::node_init_nonroot" [] h r h' cs) :
    r = digest64V (initState512 (nodeSalt false) DomainTag.ixB2mNode.personal) ∧ h' = h := by
  obtain ⟨rfl, rfl, -⟩ := «B2M16::node_init_nonroot».obs ev
  have hd : initState512 (nodeSalt false) DomainTag.ixB2mNode.personal =
      ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
       0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x71acb499996ec502, 0x5be0fc6f3c1b4516⟩ := by
    apply digest64_eq_of_words
    rw [← nodeInit64Nat_eq false]; decide
  rw [hd]
  refine ⟨?_, rfl⟩
  simp only [digest64V, u64W_iv0, u64W_iv1, u64W_iv2, u64W_iv3, u64W_iv4_nr, u64W_iv5,
    u64W_node6, u64W_node7]

theorem node_init_root_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::node_init_root" [] h r h' cs) :
    r = digest64V (initState512 (nodeSalt true) DomainTag.ixB2mNode.personal) ∧ h' = h := by
  obtain ⟨rfl, rfl, -⟩ := «B2M16::node_init_root».obs ev
  have hd : initState512 (nodeSalt true) DomainTag.ixB2mNode.personal =
      ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
       0x510e527fade682d0, 0x9b05688c2b3e6c1f, 0x71acb499996ec502, 0x5be0fc6f3c1b4516⟩ := by
    apply digest64_eq_of_words
    rw [← nodeInit64Nat_eq true]; decide
  rw [hd]
  refine ⟨?_, rfl⟩
  simp only [digest64V, u64W_iv0, u64W_iv1, u64W_iv2, u64W_iv3, u64W_iv4_r, u64W_iv5,
    u64W_node6, u64W_node7]

theorem leaf_init_refines {chunkIdx : UInt64} {len : Nat} (hlen : len ≤ 16384) {isRoot : Bool}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::leaf_init"
      [u64W chunkIdx, u64W len.toUInt64, .field (if isRoot then 1 else 0)] h r h' cs) :
    r = digest64V (initState512 (leafSalt chunkIdx len.toUInt32 isRoot)
      DomainTag.ixB2mLeaf.personal) ∧ h' = h := by
  obtain ⟨vh4, _, _, vb4, _, _, vf0, vf1, _, _, vz0, _, _, vz1,
    evh4, hseg, pr0, ex0, pr1, ex1, rfl, rfl, -⟩ := «B2M16::leaf_init».obs ev
  have hiv4 : (.tuple [.field 209, .field 130, .field 230, .field 173,
      .field 127, .field 82, .field 14, .field 81] : SourceValue F) =
      u64W (0x510e527fade682d1 : UInt64) :=
    u64W_const _ 209 130 230 173 127 82 14 81 (by decide)
  rw [hiv4] at evh4
  obtain ⟨rfl, rfl⟩ := u64_xor_refines evh4
  rcases hseg with ⟨h0, rfl, rfl, -⟩ | ⟨hne, rfl, rfl, -⟩
  · cases isRoot with
    | true => simp at h0
    | false =>
      obtain rfl := ok_inj ((proj_u64W_local (w := len.toUInt64) (by decide)).symm.trans pr0)
      obtain ⟨rfl, rfl⟩ := u8_xor_w (a := 31) ex0
      obtain rfl := ok_inj ((proj_u64W_local (w := len.toUInt64) (by decide)).symm.trans pr1)
      obtain ⟨rfl, rfl⟩ := u8_xor_w (a := 108) ex1
      have h5 : (.tuple [bv (31 ^^^ u64b len.toUInt64 0), bv (108 ^^^ u64b len.toUInt64 1),
          .field 62, .field 43, .field 140, .field 104, .field 5, .field 155] : SourceValue F) =
          u64W ((0x9b05688c2b3e6c1f : UInt64) ^^^ len.toUInt64) := by
        have hlen_hi : u64b len.toUInt64 2 = 0 ∧ u64b len.toUInt64 3 = 0 ∧
            u64b len.toUInt64 4 = 0 ∧ u64b len.toUInt64 5 = 0 ∧
            u64b len.toUInt64 6 = 0 ∧ u64b len.toUInt64 7 = 0 := by
          have hl : len.toUInt64.toNat = len := by
            simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨UInt8.toNat_inj.mp (by rw [u64b_2, hl]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_3, hl]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_4, hl]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_5, hl]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_6, hl]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_7, hl]; change _ = 0; omega)⟩
        have hb : u64b (0x9b05688c2b3e6c1f : UInt64) 0 = 31 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 1 = 108 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 2 = 62 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 3 = 43 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 4 = 140 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 5 = 104 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 6 = 5 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 7 = 155 := by decide
        rw [← Refine.Aggr.Blake2b512.u64_xor_bytes, u64W_ofBytes]
        simp only [hb, hlen_hi, UInt8.xor_zero]; rfl
      have hinit : initState512 (leafSalt chunkIdx len.toUInt32 false) DomainTag.ixB2mLeaf.personal =
          ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
           0x510e527fade682d1 ^^^ chunkIdx, 0x9b05688c2b3e6c1f ^^^ len.toUInt64,
           0x73acb499996ec502, 0x5be0fc6f3c18401c⟩ := by
        apply digest64_eq_of_words
        rw [← leafInit64Nat_eq chunkIdx len.toUInt32 false]
        have hl32 : len.toUInt32.toNat = len := by
          simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hl64 : len.toUInt64.toNat = len := by
          simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hm1 : chunkIdx.toNat.mod 18446744073709551616 = chunkIdx.toNat :=
          Nat.mod_eq_of_lt chunkIdx.toNat_lt
        have hm2 : len.mod 4294967296 = len := Nat.mod_eq_of_lt (by omega)
        simp only [leafInit64Nat, digest64WordsOfDigest, IxCCAiur.IxVM.B2M16Linear.iv64Words,
          IxCCAiur.IxVM.B2M16Linear.mod64, IxCCAiur.IxVM.B2M16Linear.mod32,
          Bool.false_eq_true, ↓reduceIte, UInt64.toNat_xor, hl32, hl64, hm1, hm2]
        rw [show (0x510e527fade682d1 : UInt64).toNat = 5840696475078001361 from by decide,
            show (0x9b05688c2b3e6c1f : UInt64).toNat = 11170449401992604703 from by decide]
        rfl
      rw [hinit, h5]
      refine ⟨?_, rfl⟩
      simp only [digest64V, u64W_iv0, u64W_iv1, u64W_iv2, u64W_iv3, u64W_leaf6, u64W_leaf7]
  · cases isRoot with
    | false => exact absurd rfl hne
    | true =>
      obtain rfl := ok_inj ((proj_u64W_local (w := len.toUInt64) (by decide)).symm.trans pr0)
      obtain ⟨rfl, rfl⟩ := u8_xor_w (a := 31) ex0
      obtain rfl := ok_inj ((proj_u64W_local (w := len.toUInt64) (by decide)).symm.trans pr1)
      obtain ⟨rfl, rfl⟩ := u8_xor_w (a := 108) ex1
      have h5 : (.tuple [bv (31 ^^^ u64b len.toUInt64 0), bv (108 ^^^ u64b len.toUInt64 1),
          .field 62, .field 43, .field 141, .field 104, .field 5, .field 155] : SourceValue F) =
          u64W ((0x9b05688c2b3e6c1f : UInt64) ^^^ (len.toUInt64 + 4294967296)) := by
        have hlen_bytes : u64b (len.toUInt64 + 4294967296) 0 = u64b len.toUInt64 0 ∧
            u64b (len.toUInt64 + 4294967296) 1 = u64b len.toUInt64 1 ∧
            u64b (len.toUInt64 + 4294967296) 2 = 0 ∧
            u64b (len.toUInt64 + 4294967296) 3 = 0 ∧
            u64b (len.toUInt64 + 4294967296) 4 = 1 ∧
            u64b (len.toUInt64 + 4294967296) 5 = 0 ∧
            u64b (len.toUInt64 + 4294967296) 6 = 0 ∧
            u64b (len.toUInt64 + 4294967296) 7 = 0 := by
          have hl : len.toUInt64.toNat = len := by
            simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hsum : (len.toUInt64 + 4294967296).toNat = len + 4294967296 := by
            rw [UInt64.toNat_add, hl, show (4294967296 : UInt64).toNat = 4294967296 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          refine ⟨UInt8.toNat_inj.mp (by rw [u64b_0, u64b_0, hsum, hl]; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_1, u64b_1, hsum, hl]; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_2, hsum]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_3, hsum]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_4, hsum]; change _ = 1; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_5, hsum]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_6, hsum]; change _ = 0; omega),
                  UInt8.toNat_inj.mp (by rw [u64b_7, hsum]; change _ = 0; omega)⟩
        have hb : u64b (0x9b05688c2b3e6c1f : UInt64) 0 = 31 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 1 = 108 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 2 = 62 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 3 = 43 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 4 = 140 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 5 = 104 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 6 = 5 ∧
            u64b (0x9b05688c2b3e6c1f : UInt64) 7 = 155 := by decide
        rw [← Refine.Aggr.Blake2b512.u64_xor_bytes, u64W_ofBytes]
        simp only [hb, hlen_bytes, UInt8.xor_zero, show (140 : UInt8) ^^^ 1 = 141 from rfl]; rfl
      have hinit : initState512 (leafSalt chunkIdx len.toUInt32 true) DomainTag.ixB2mLeaf.personal =
          ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
           0x510e527fade682d1 ^^^ chunkIdx, 0x9b05688c2b3e6c1f ^^^ (len.toUInt64 + 4294967296),
           0x73acb499996ec502, 0x5be0fc6f3c18401c⟩ := by
        apply digest64_eq_of_words
        rw [← leafInit64Nat_eq chunkIdx len.toUInt32 true]
        have hl32 : len.toUInt32.toNat = len := by
          simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hl64 : len.toUInt64.toNat = len := by
          simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hsum : (len.toUInt64 + 4294967296).toNat = len + 4294967296 := by
          rw [UInt64.toNat_add, hl64, show (4294967296 : UInt64).toNat = 4294967296 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have hm1 : chunkIdx.toNat.mod 18446744073709551616 = chunkIdx.toNat :=
          Nat.mod_eq_of_lt chunkIdx.toNat_lt
        have hm2 : len.mod 4294967296 = len := Nat.mod_eq_of_lt (by omega)
        simp only [leafInit64Nat, digest64WordsOfDigest, IxCCAiur.IxVM.B2M16Linear.iv64Words,
          IxCCAiur.IxVM.B2M16Linear.mod64, IxCCAiur.IxVM.B2M16Linear.mod32,
          ↓reduceIte, UInt64.toNat_xor, hl32, hsum, hm1, hm2]
        rw [show (0x510e527fade682d1 : UInt64).toNat = 5840696475078001361 from by decide,
            show (0x9b05688c2b3e6c1f : UInt64).toNat = 11170449401992604703 from by decide]
        rfl
      rw [hinit, h5]
      refine ⟨?_, rfl⟩
      simp only [digest64V, u64W_iv0, u64W_iv1, u64W_iv2, u64W_iv3, u64W_leaf6, u64W_leaf7]

/-! ## Streaming block extraction (`take_word8`, `take_words4`, `take_block128`, `take_chunk_blocks`) -/

private theorem word64_of_list (l : List UInt8) (off : Nat) :
    word64 ⟨l.toArray⟩ off =
      Refine.Aggr.Blake2b512.u64OfBytes (l.getD off 0) (l.getD (off + 1) 0) (l.getD (off + 2) 0)
        (l.getD (off + 3) 0) (l.getD (off + 4) 0) (l.getD (off + 5) 0)
        (l.getD (off + 6) 0) (l.getD (off + 7) 0) := by
  have hb : ∀ i, byteOrZero ⟨l.toArray⟩ i = l.getD i 0 := by
    intro i
    unfold byteOrZero
    have hsz : (⟨l.toArray⟩ : ByteArray).size = l.length := by simp [ByteArray.size]
    by_cases hi : i < l.length
    · have hba : i < (⟨l.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
      simp only [hba, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rfl
    · have hba : ¬ i < (⟨l.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
      simp only [hba, ↓reduceDIte, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat]
  unfold word64
  simp only [hb, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have h0 := (l.getD off 0).toNat_lt
  have h1 := (l.getD (off + 1) 0).toNat_lt
  have h2 := (l.getD (off + 2) 0).toNat_lt
  have h3 := (l.getD (off + 3) 0).toNat_lt
  have h4 := (l.getD (off + 4) 0).toNat_lt
  have h5 := (l.getD (off + 5) 0).toNat_lt
  have h6 := (l.getD (off + 6) 0).toNat_lt
  have h7 := (l.getD (off + 7) 0).toNat_lt
  rw [show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl, show (24 : UInt64).toNat % 64 = 24 from rfl,
    show (32 : UInt64).toNat % 64 = 32 from rfl, show (40 : UInt64).toNat % 64 = 40 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl, show (56 : UInt64).toNat % 64 = 56 from rfl]
  simp only [Nat.shiftLeft_eq]
  have hm : ∀ (a sh : Nat), a < 256 → sh ≤ 56 → (a * 2 ^ sh) % 2 ^ 64 = a * 2 ^ sh := fun a sh ha hsh =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos sh))
      (by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm _ 8 h1 (by omega), hm _ 16 h2 (by omega), hm _ 24 h3 (by omega),
      hm _ 32 h4 (by omega), hm _ 40 h5 (by omega), hm _ 48 h6 (by omega),
      hm _ 56 h7 (by omega)]
  have hlor : ∀ (a b k : Nat), a < 2 ^ k → a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
    intro a b k ha
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    by_cases hi : i < k
    · have hlow : (b * 2 ^ k).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ k ≤ i by omega]
      have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
        have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
          rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        obtain ⟨m, hm⟩ := Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (show 1 ≤ k - i by omega))
        rw [← Nat.zero_add i, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow,
          Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc, Nat.mul_comm b 2,
          Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hlow, Bool.or_false, hadd]
    · have hlow : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
        rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
      simp only [show k ≤ i by omega, decide_true, Bool.true_and]
      rw [Nat.mul_comm (2 ^ k) b, ← Nat.sub_add_cancel (show k ≤ i by omega),
        ← Nat.testBit_div_two_pow, Nat.sub_add_cancel (show k ≤ i by omega), hdiv]
  rw [hlor _ _ 8 (by omega), hlor _ _ 16 (by omega), hlor _ _ 24 (by omega),
      hlor _ _ 32 (by omega), hlor _ _ 40 (by omega), hlor _ _ 48 (by omega),
      hlor _ _ 56 (by omega)]
  omega

private theorem word64_drop (l : List UInt8) (k off : Nat) :
    word64 ⟨(l.drop k).toArray⟩ off = word64 ⟨l.toArray⟩ (k + off) := by
  rw [word64_of_list, word64_of_list]
  have hget : ∀ i, (l.drop k).getD i 0 = l.getD (k + i) 0 := by
    intro i; simp [List.getD, List.getElem?_drop]
  simp only [hget, Nat.add_assoc]

theorem take_word8_refines {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l inp)
    (ev : ObsFn W "B2M16::take_word8" [inp] h r h' cs) :
    h' = h ∧
    ((l.length < 8 ∧
        r = .construct "B2M16::Word8Read" "Short" [u64W (word64 ⟨l.toArray⟩ 0), .field (l.length : F)]) ∨
     (8 ≤ l.length ∧ ∃ rest,
        r = .construct "B2M16::Word8Read" "Full" [u64W (word64 ⟨l.toArray⟩ 0), rest] ∧
        Stream h (l.drop 8) rest)) := by
  have hmk : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (xs : List UInt8),
      (b0 = xs.getD 0 0) → (b1 = xs.getD 1 0) → (b2 = xs.getD 2 0) → (b3 = xs.getD 3 0) →
      (b4 = xs.getD 4 0) → (b5 = xs.getD 5 0) → (b6 = xs.getD 6 0) → (b7 = xs.getD 7 0) →
      (.tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] : SourceValue F) =
        u64W (word64 ⟨xs.toArray⟩ 0) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 xs h0 h1 h2 h3 h4 h5 h6 h7
    rw [word64_of_list, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, u64W_ofBytes]
  rcases «B2M16::take_word8».obs ev with
    ⟨l0, rfl, rfl, -⟩ |
    ⟨_, _, l0, l1, rfl, rfl, -⟩ |
    ⟨_, _, _, _, l0, l1, l2, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, l0, l1, l2, l3, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, l0, l1, l2, l3, l4, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, l0, l1, l2, l3, l4, l5, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, l0, l1, l2, l3, l4, l5, l6, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, l0, l1, l2, l3, l4, l5, l6, l7, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l0, l1, l2, l3, l4, l5, l6, l7, rfl, rfl, -⟩
  · obtain rfl := stream_nil_inv hs l0
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk 0 0 0 0 0 0 0 0 [] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain rfl := stream_nil_inv q0 l1
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 0 0 0 0 0 0 0 [b0] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain rfl := stream_nil_inv q1 l2
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 0 0 0 0 0 0 [b0, b1] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain rfl := stream_nil_inv q2 l3
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 b2 0 0 0 0 0 [b0, b1, b2] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain rfl := stream_nil_inv q3 l4
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 b2 b3 0 0 0 0 [b0, b1, b2, b3] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain ⟨b4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
    obtain rfl := stream_nil_inv q4 l5
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 b2 b3 b4 0 0 0 [b0, b1, b2, b3, b4] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain ⟨b4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
    obtain ⟨b5, t5, rfl, rfl, q5⟩ := stream_cons_inv q4 l5
    obtain rfl := stream_nil_inv q5 l6
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 b2 b3 b4 b5 0 0 [b0, b1, b2, b3, b4, b5] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain ⟨b4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
    obtain ⟨b5, t5, rfl, rfl, q5⟩ := stream_cons_inv q4 l5
    obtain ⟨b6, t6, rfl, rfl, q6⟩ := stream_cons_inv q5 l6
    obtain rfl := stream_nil_inv q6 l7
    exact ⟨rfl, .inl ⟨by simp, by rw [← hmk b0 b1 b2 b3 b4 b5 b6 0 [b0, b1, b2, b3, b4, b5, b6] rfl rfl rfl rfl rfl rfl rfl rfl]; rfl⟩⟩
  · obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
    obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
    obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
    obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
    obtain ⟨b4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
    obtain ⟨b5, t5, rfl, rfl, q5⟩ := stream_cons_inv q4 l5
    obtain ⟨b6, t6, rfl, rfl, q6⟩ := stream_cons_inv q5 l6
    obtain ⟨b7, t7, rfl, rfl, q7⟩ := stream_cons_inv q6 l7
    refine ⟨rfl, .inr ⟨by simp, _, ?_, by simpa using q7⟩⟩
    rw [← hmk b0 b1 b2 b3 b4 b5 b6 b7 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: t7)
      rfl rfl rfl rfl rfl rfl rfl rfl]

private theorem word64_zero_of_ge (l : List UInt8) (off : Nat) (h : l.length ≤ off) :
    word64 ⟨l.toArray⟩ off = 0 := by
  rw [word64_of_list]
  have hg : ∀ i, l.length ≤ i → l.getD i 0 = 0 := fun i hi => by
    simp [List.getD, List.getElem?_eq_none hi]
  rw [hg off h, hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega),
      hg (off + 4) (by omega), hg (off + 5) (by omega), hg (off + 6) (by omega),
      hg (off + 7) (by omega)]
  decide

private theorem u64W_zero_tuple :
    (.tuple [.field 0, .field 0, .field 0, .field 0,
             .field 0, .field 0, .field 0, .field 0] : SourceValue F) = u64W 0 :=
  u64W_const 0 0 0 0 0 0 0 0 0 (by decide)

/-- Deployed tuple of four 64-bit words starting at `off` in `l`. -/
def quad4V (l : List UInt8) (off : Nat) : SourceValue F :=
  .tuple [u64W (word64 ⟨l.toArray⟩ off), u64W (word64 ⟨l.toArray⟩ (off + 8)),
          u64W (word64 ⟨l.toArray⟩ (off + 16)), u64W (word64 ⟨l.toArray⟩ (off + 24))]

theorem take_words4_refines {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l inp)
    (ev : ObsFn W "B2M16::take_words4" [inp] h r h' cs) :
    h' = h ∧
    ((l.length < 32 ∧
        r = .construct "B2M16::Words4Read" "Short" [quad4V l 0, .field (l.length : F)]) ∨
     (32 ≤ l.length ∧ ∃ rest,
        r = .construct "B2M16::Words4Read" "Full" [quad4V l 0, rest] ∧
        Stream h (l.drop 32) rest)) := by
  rcases «B2M16::take_words4».obs ev with
    ⟨_, _, _, _, e0, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, e0, e1, rfl, op1, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e0, e1, e2, rfl, op2, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, rfl, op3, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, rfl, rfl, -⟩
  · obtain ⟨rfl, h0⟩ := take_word8_refines hs e0
    rcases h0 with ⟨hlt, h0⟩ | ⟨_, _, h0, _⟩
    · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
      rcases h0 with ⟨rfl, rfl⟩
      refine ⟨rfl, .inl ⟨by omega, ?_⟩⟩
      simp only [quad4V, u64W_zero_tuple,
        word64_zero_of_ge l 8 (by omega), word64_zero_of_ge l 16 (by omega),
        word64_zero_of_ge l 24 (by omega)]
    · simp at h0
  · obtain ⟨rfl, h0⟩ := take_word8_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_word8_refines s1 e1
    rcases h1 with ⟨hlt1, h1⟩ | ⟨_, _, h1, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
      rcases h1 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op1
      have hlen : (8 : F) + ((l.drop 8).length : F) = (l.length : F) := by
        rw [show (8 : F) = ((8 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨rfl, .inl ⟨by simp at hlt1; omega, ?_⟩⟩
      rw [hlen]
      simp only [quad4V, u64W_zero_tuple, word64_drop, Nat.add_zero,
        word64_zero_of_ge l 16 (by simp at hlt1; omega),
        word64_zero_of_ge l 24 (by simp at hlt1; omega)]
    · simp at h1
  · obtain ⟨rfl, h0⟩ := take_word8_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_word8_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_word8_refines s2 e2
    rcases h2 with ⟨hlt2, h2⟩ | ⟨_, _, h2, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
      rcases h2 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op2
      simp at hge1 hlt2
      have hlen : (16 : F) + ((l.drop 16).length : F) = (l.length : F) := by
        rw [show (16 : F) = ((16 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨rfl, .inl ⟨by omega, ?_⟩⟩
      rw [hlen]
      simp only [quad4V, u64W_zero_tuple, word64_drop, Nat.add_zero,
        word64_zero_of_ge l 24 (by omega)]
    · simp at h2
  · obtain ⟨rfl, h0⟩ := take_word8_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_word8_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_word8_refines s2 e2
    rcases h2 with ⟨_, h2⟩ | ⟨hge2, _, h2, s3⟩; · simp at h2
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
    rcases h2 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s3; simp only [Nat.reduceAdd] at s3
    obtain ⟨rfl, h3⟩ := take_word8_refines s3 e3
    rcases h3 with ⟨hlt3, h3⟩ | ⟨_, _, h3, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h3
      rcases h3 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op3
      simp at hge1 hge2 hlt3
      have hlen : (24 : F) + ((l.drop 24).length : F) = (l.length : F) := by
        rw [show (24 : F) = ((24 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨rfl, .inl ⟨by omega, ?_⟩⟩
      rw [hlen]
      simp only [quad4V, word64_drop, Nat.add_zero]
    · simp at h3
  · obtain ⟨rfl, h0⟩ := take_word8_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_word8_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_word8_refines s2 e2
    rcases h2 with ⟨_, h2⟩ | ⟨hge2, _, h2, s3⟩; · simp at h2
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
    rcases h2 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s3; simp only [Nat.reduceAdd] at s3
    obtain ⟨rfl, h3⟩ := take_word8_refines s3 e3
    rcases h3 with ⟨_, h3⟩ | ⟨hge3, _, h3, s4⟩; · simp at h3
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h3
    rcases h3 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s4; simp only [Nat.reduceAdd] at s4
    refine ⟨rfl, .inr ⟨by simp at hge3; omega, _, ?_, s4⟩⟩
    simp only [quad4V, word64_drop, Nat.add_zero]

/-- Pointer target type of `B2M16::BlockRef = &[[Field; 8]; 16]`. -/
abbrev block128Ty : Aiur.Ty := .tuple (List.replicate 16 (.tuple (List.replicate 8 .field)))

private theorem u64W_type (w : UInt64) : Value.type (u64W w) = .tuple (List.replicate 8 .field) := by
  rw [u64W, u64v_eq]; simp [Value.type, bv, List.replicate]

theorem block128V_type (b : Block) : Value.type (block128V b) = block128Ty := by
  simp only [block128V, Value.type, u64W_type, block128Ty, List.map, List.replicate]

/-- A deployed `B2M16::BlockRef` pointing in heap `h` to `b : Block`. -/
def RepBlock128 (h : Heap F) (b : Block) (v : SourceValue F) : Prop :=
  ∃ idx, v = .ptr block128Ty idx ∧ h[idx]? = some (block128V b)

theorem RepBlock128.mono {h₁ h₂ : Heap F} {b : Block} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepBlock128 h₁ b v) : RepBlock128 h₂ b v := by
  obtain ⟨idx, rfl, hg⟩ := r
  exact ⟨idx, rfl, ext.getElem?_eq hg⟩

theorem RepBlock128.load {h : Heap F} {b : Block} {v : SourceValue F}
    (r : RepBlock128 h b v) : loadValue h v = .ok (block128V b) := by
  obtain ⟨idx, rfl, hg⟩ := r
  simp [loadValue, hg, block128V_type, bind, Except.bind, pure, Except.pure]

private theorem repBlock128_snoc (h : Heap F) (b : Block) (v : SourceValue F) (ty : Aiur.Ty)
    (hty : ty = block128Ty) (hv : v = block128V b) :
    RepBlock128 (h ++ [v]) b (.ptr ty h.length) :=
  ⟨h.length, by rw [hty], by rw [List.getElem?_concat_length, hv]⟩

theorem take_block128_refines {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l inp)
    (ev : ObsFn W "B2M16::take_block128" [inp] h r h' cs) :
    Heap.Extends h h' ∧
    ((l.length < 128 ∧ ∃ blk,
        r = .construct "B2M16::Block128Read" "Short" [blk, .field (l.length : F)] ∧
        RepBlock128 h' (bytesBlock ⟨l.toArray⟩ 0) blk) ∨
     (128 ≤ l.length ∧ ∃ blk rest,
        r = .construct "B2M16::Block128Read" "Full" [blk, rest] ∧
        RepBlock128 h' (bytesBlock ⟨l.toArray⟩ 0) blk ∧
        Stream h' (l.drop 128) rest)) := by
  have hprojQ : ∀ (xs : List UInt8) (off : Nat),
      projectValue (quad4V xs off) 0 = .ok (u64W (word64 ⟨xs.toArray⟩ off)) ∧
      projectValue (quad4V xs off) 1 = .ok (u64W (word64 ⟨xs.toArray⟩ (off + 8))) ∧
      projectValue (quad4V xs off) 2 = .ok (u64W (word64 ⟨xs.toArray⟩ (off + 16))) ∧
      projectValue (quad4V xs off) 3 = .ok (u64W (word64 ⟨xs.toArray⟩ (off + 24))) := fun _ _ =>
    ⟨rfl, rfl, rfl, rfl⟩
  rcases «B2M16::take_block128».obs ev with
    ⟨_, _, _, _, _, _, _, _, _, e0, rfl, hm, p0, p1, p2, p3, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, e1, rfl, hm,
      p0, p1, p2, p3, p4, p5, p6, p7, op1, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      e0, e1, e2, rfl, hm, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, op2, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      e0, e1, e2, e3, rfl, hm,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, op3, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      e0, e1, e2, e3, rfl, hm,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, rfl, -⟩
  · obtain ⟨rfl, h0⟩ := take_words4_refines hs e0
    rcases h0 with ⟨hlt, h0⟩ | ⟨_, _, h0, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
      rcases h0 with ⟨rfl, rfl⟩
      obtain rfl := ok_inj ((hprojQ l 0).1.symm.trans p0)
      obtain rfl := ok_inj ((hprojQ l 0).2.1.symm.trans p1)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.1.symm.trans p2)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.2.symm.trans p3)
      subst hm
      refine ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl,
        repBlock128_snoc _ _ _ _ (by simp only [u64W_type, block128Ty, List.replicate]) ?_⟩⟩
      simp only [u64W_zero_tuple, block128V, bytesBlock,
        word64_zero_of_ge l 32 (by omega), word64_zero_of_ge l 40 (by omega),
        word64_zero_of_ge l 48 (by omega), word64_zero_of_ge l 56 (by omega),
        word64_zero_of_ge l 64 (by omega), word64_zero_of_ge l 72 (by omega),
        word64_zero_of_ge l 80 (by omega), word64_zero_of_ge l 88 (by omega),
        word64_zero_of_ge l 96 (by omega), word64_zero_of_ge l 104 (by omega),
        word64_zero_of_ge l 112 (by omega), word64_zero_of_ge l 120 (by omega)]
    · simp at h0
  · obtain ⟨rfl, h0⟩ := take_words4_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_words4_refines s1 e1
    rcases h1 with ⟨hlt1, h1⟩ | ⟨_, _, h1, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
      rcases h1 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op1
      obtain rfl := ok_inj ((hprojQ l 0).1.symm.trans p0)
      obtain rfl := ok_inj ((hprojQ l 0).2.1.symm.trans p1)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.1.symm.trans p2)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.2.symm.trans p3)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).1.symm.trans p4)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.1.symm.trans p5)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.1.symm.trans p6)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.2.symm.trans p7)
      subst hm
      have hltL : l.length < 64 := by simp at hlt1; omega
      have hlen : (32 : F) + ((l.drop 32).length : F) = (l.length : F) := by
        rw [show (32 : F) = ((32 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, by rw [hlen],
        repBlock128_snoc _ _ _ _ (by simp only [u64W_type, block128Ty, List.replicate]) ?_⟩⟩
      simp only [u64W_zero_tuple, block128V, bytesBlock, word64_drop, Nat.add_zero,
        word64_zero_of_ge l 64 (by omega), word64_zero_of_ge l 72 (by omega),
        word64_zero_of_ge l 80 (by omega), word64_zero_of_ge l 88 (by omega),
        word64_zero_of_ge l 96 (by omega), word64_zero_of_ge l 104 (by omega),
        word64_zero_of_ge l 112 (by omega), word64_zero_of_ge l 120 (by omega)]
    · simp at h1
  · obtain ⟨rfl, h0⟩ := take_words4_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_words4_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_words4_refines s2 e2
    rcases h2 with ⟨hlt2, h2⟩ | ⟨_, _, h2, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
      rcases h2 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op2
      obtain rfl := ok_inj ((hprojQ l 0).1.symm.trans p0)
      obtain rfl := ok_inj ((hprojQ l 0).2.1.symm.trans p1)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.1.symm.trans p2)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.2.symm.trans p3)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).1.symm.trans p4)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.1.symm.trans p5)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.1.symm.trans p6)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.2.symm.trans p7)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).1.symm.trans p8)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.1.symm.trans p9)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.1.symm.trans p10)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.2.symm.trans p11)
      subst hm
      simp at hge1 hlt2
      have hltL : l.length < 96 := by omega
      have hlen : (64 : F) + ((l.drop 64).length : F) = (l.length : F) := by
        rw [show (64 : F) = ((64 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, by rw [hlen],
        repBlock128_snoc _ _ _ _ (by simp only [u64W_type, block128Ty, List.replicate]) ?_⟩⟩
      simp only [u64W_zero_tuple, block128V, bytesBlock, word64_drop, Nat.add_zero,
        word64_zero_of_ge l 96 (by omega), word64_zero_of_ge l 104 (by omega),
        word64_zero_of_ge l 112 (by omega), word64_zero_of_ge l 120 (by omega)]
    · simp at h2
  · obtain ⟨rfl, h0⟩ := take_words4_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_words4_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_words4_refines s2 e2
    rcases h2 with ⟨_, h2⟩ | ⟨hge2, _, h2, s3⟩; · simp at h2
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
    rcases h2 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s3; simp only [Nat.reduceAdd] at s3
    obtain ⟨rfl, h3⟩ := take_words4_refines s3 e3
    rcases h3 with ⟨hlt3, h3⟩ | ⟨_, _, h3, _⟩; ·
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h3
      rcases h3 with ⟨rfl, rfl⟩
      obtain rfl := binop_add op3
      obtain rfl := ok_inj ((hprojQ l 0).1.symm.trans p0)
      obtain rfl := ok_inj ((hprojQ l 0).2.1.symm.trans p1)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.1.symm.trans p2)
      obtain rfl := ok_inj ((hprojQ l 0).2.2.2.symm.trans p3)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).1.symm.trans p4)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.1.symm.trans p5)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.1.symm.trans p6)
      obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.2.symm.trans p7)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).1.symm.trans p8)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.1.symm.trans p9)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.1.symm.trans p10)
      obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.2.symm.trans p11)
      obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).1.symm.trans p12)
      obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.1.symm.trans p13)
      obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.2.1.symm.trans p14)
      obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.2.2.symm.trans p15)
      subst hm
      simp at hge1 hge2 hlt3
      have hltL : l.length < 128 := by omega
      have hlen : (96 : F) + ((l.drop 96).length : F) = (l.length : F) := by
        rw [show (96 : F) = ((96 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
      refine ⟨Heap.Extends.snoc _ _, .inl ⟨hltL, _, by rw [hlen],
        repBlock128_snoc _ _ _ _ (by simp only [u64W_type, block128Ty, List.replicate]) ?_⟩⟩
      simp only [block128V, bytesBlock, word64_drop, Nat.add_zero]
    · simp at h3
  · obtain ⟨rfl, h0⟩ := take_words4_refines hs e0
    rcases h0 with ⟨_, h0⟩ | ⟨hge0, _, h0, s1⟩; · simp at h0
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h0
    rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨rfl, h1⟩ := take_words4_refines s1 e1
    rcases h1 with ⟨_, h1⟩ | ⟨hge1, _, h1, s2⟩; · simp at h1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s2; simp only [Nat.reduceAdd] at s2
    obtain ⟨rfl, h2⟩ := take_words4_refines s2 e2
    rcases h2 with ⟨_, h2⟩ | ⟨hge2, _, h2, s3⟩; · simp at h2
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h2
    rcases h2 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s3; simp only [Nat.reduceAdd] at s3
    obtain ⟨rfl, h3⟩ := take_words4_refines s3 e3
    rcases h3 with ⟨_, h3⟩ | ⟨hge3, _, h3, s4⟩; · simp at h3
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at h3
    rcases h3 with ⟨rfl, rfl⟩
    rw [List.drop_drop] at s4; simp only [Nat.reduceAdd] at s4
    obtain rfl := ok_inj ((hprojQ l 0).1.symm.trans p0)
    obtain rfl := ok_inj ((hprojQ l 0).2.1.symm.trans p1)
    obtain rfl := ok_inj ((hprojQ l 0).2.2.1.symm.trans p2)
    obtain rfl := ok_inj ((hprojQ l 0).2.2.2.symm.trans p3)
    obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).1.symm.trans p4)
    obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.1.symm.trans p5)
    obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.1.symm.trans p6)
    obtain rfl := ok_inj ((hprojQ (l.drop 32) 0).2.2.2.symm.trans p7)
    obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).1.symm.trans p8)
    obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.1.symm.trans p9)
    obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.1.symm.trans p10)
    obtain rfl := ok_inj ((hprojQ (l.drop 64) 0).2.2.2.symm.trans p11)
    obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).1.symm.trans p12)
    obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.1.symm.trans p13)
    obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.2.1.symm.trans p14)
    obtain rfl := ok_inj ((hprojQ (l.drop 96) 0).2.2.2.symm.trans p15)
    subst hm
    refine ⟨Heap.Extends.snoc _ _, .inr ⟨by simp at hge1 hge2 hge3; omega, _, _, rfl,
      repBlock128_snoc _ _ _ _ (by simp only [u64W_type, block128Ty, List.replicate]) ?_,
      stream_mono (Heap.Extends.snoc _ _) s4⟩⟩
    simp only [block128V, bytesBlock, word64_drop, Nat.add_zero]

/-- Linked list of `B2M16::BlockRef` values (`Lists::List<BlockRef>`). -/
inductive RepBlockList (h : Heap F) : List Block → SourceValue F → Prop where
  | nil {idx : Nat} :
      h[idx]? = some (.construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Nil" []) →
      RepBlockList h [] (.ptr (.enum Names.«Lists::Node<&[[Field; 8]; 16]>») idx)
  | cons {idx : Nat} {b : Block} {bv restV : SourceValue F} {bs : List Block} :
      RepBlock128 h b bv →
      h[idx]? = some (.construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Cons" [bv, restV]) →
      RepBlockList h bs restV →
      RepBlockList h (b :: bs) (.ptr (.enum Names.«Lists::Node<&[[Field; 8]; 16]>») idx)

theorem RepBlockList.mono {h₁ h₂ : Heap F} {bs : List Block} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepBlockList h₁ bs v) : RepBlockList h₂ bs v := by
  induction r with
  | nil hg => exact .nil (ext.getElem?_eq hg)
  | cons hb hg _ ih => exact .cons (hb.mono ext) (ext.getElem?_eq hg) ih

private theorem RepBlockList.load_nil {h : Heap F} {v : SourceValue F}
    (r : RepBlockList h [] v) :
    loadValue h v = .ok (.construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Nil" []) := by
  cases r with
  | nil hg => simp [loadValue, hg, bind, Except.bind, pure, Except.pure]

private theorem RepBlockList.load_cons {h : Heap F} {b : Block} {bs : List Block}
    {v : SourceValue F} (r : RepBlockList h (b :: bs) v) :
    ∃ bv restV,
      loadValue h v = .ok (.construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Cons" [bv, restV]) ∧
      RepBlock128 h b bv ∧ RepBlockList h bs restV := by
  cases r with
  | cons hb hg hr =>
    exact ⟨_, _, by simp [loadValue, hg, bind, Except.bind, pure, Except.pure], hb, hr⟩

/-- Pure block-list mirror of `B2M16::take_chunk_blocks`. -/
def chunkBlocksModel (l : List UInt8) (blockNo : Nat) : List Block :=
  if _h : blockNo ≥ 128 then []
  else match l with
    | [] => if blockNo = 0 then [Block.zero] else []
    | _ :: _ =>
      if 128 ≤ l.length then
        bytesBlock ⟨l.toArray⟩ 0 :: chunkBlocksModel (l.drop 128) (blockNo + 1)
      else
        [bytesBlock ⟨l.toArray⟩ 0]
termination_by 128 - blockNo
decreasing_by omega

theorem take_chunk_blocks_refines :
    ∀ (rem : Nat) {blockNo : Nat} (hbn : blockNo + rem = 128)
      {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Stream h l inp →
      ObsFn W "B2M16::take_chunk_blocks" [inp, .field (blockNo : F)] h r h' cs →
      Heap.Extends h h' ∧
      ∃ blksV restV,
        r = .tuple [blksV, .field ((min l.length (128 * rem) : Nat) : F), restV] ∧
        RepBlockList h' (chunkBlocksModel l blockNo) blksV ∧
        Stream h' (l.drop (128 * rem)) restV
  | rem, blockNo, hbn, l, inp, r, h, h', cs, hs, ev => by
    rcases «B2M16::take_chunk_blocks».obs ev with
      ⟨m0, _, _, _, opsub, evz, rfl, hm, rfl, -⟩ |
      ⟨_, m0, _, _, _, _, _, opsub, evz, hne1, ld, hbn0, hm1, rfl, hm2, hm3, hh', -⟩ |
      ⟨_, m0, _, _, _, opsub, evz, hne1, ld, hbnne, rfl, hm, rfl, -⟩ |
      ⟨_, m0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opsub, evz, hne1, ld, hnonnil,
        evblk, opadd, evrec, rfl, hm, oplen, rfl, -⟩ |
      ⟨_, m0, _, _, _, _, _, _, _, _, _, _, opsub, evz, hne1, ld, hnonnil,
        evblk, rfl, hm1, hm2, hm3, hh', -⟩
    · -- blockNo == 128
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      have hsub0 : (blockNo : F) - (128 : F) = 0 := by
        by_contra hc; simp [hc] at hz
      have h128 : blockNo = 128 := by
        have hEq : (blockNo : F) = (128 : F) := sub_eq_zero.mp hsub0
        exact natCast_inj_f (by omega) (by decide) hEq
      have hrem0 : rem = 0 := by omega
      subst h128 hrem0 hm
      refine ⟨Heap.Extends.snoc _ _, _, inp,
        by simp only [Nat.mul_zero, Nat.min_zero, Nat.cast_zero]; rfl, ?_,
        by simpa using stream_mono (Heap.Extends.snoc _ _) hs⟩
      rw [chunkBlocksModel.eq_def]; simp only [ge_iff_le, Nat.le_refl, ↓reduceDIte]
      exact .nil List.getElem?_concat_length
    · -- blockNo < 128, Nil, blockNo = 0
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      obtain rfl := stream_nil_inv hs ld
      have h0 : blockNo = 0 := natCast_inj_f (by omega) (by decide) (Value.field.inj hbn0)
      subst h0 hh' hm2 hm3 hm1
      have hrem128 : rem = 128 := by omega
      subst hrem128
      let v0 : SourceValue F :=
        .tuple (List.replicate 16 (.tuple [.field 0, .field 0, .field 0, .field 0,
          .field 0, .field 0, .field 0, .field 0]))
      let v1 : SourceValue F := .construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Nil" []
      let v2 : SourceValue F :=
        .construct Names.«Lists::Node<&[[Field; 8]; 16]>» "Cons"
          [.ptr (.tuple (List.map Value.type (List.replicate 16
              ((.tuple [.field 0, .field 0, .field 0, .field 0,
                        .field 0, .field 0, .field 0, .field 0]) : SourceValue F)))) m0.length,
           .ptr (.enum Names.«Lists::Node<&[[Field; 8]; 16]>») (m0 ++ [v0]).length]
      have ext1 := Heap.Extends.snoc m0 v0
      have ext2 := Heap.Extends.snoc (m0 ++ [v0]) v1
      have ext3 := Heap.Extends.snoc (m0 ++ [v0] ++ [v1]) v2
      refine ⟨ext1.trans (ext2.trans ext3), _, inp,
        by simp only [List.length_nil, Nat.zero_min, Nat.cast_zero]; rfl, ?_,
        stream_mono (ext1.trans (ext2.trans ext3)) hs⟩
      rw [chunkBlocksModel.eq_def]; simp only [ge_iff_le, show ¬ 128 ≤ 0 by omega, ↓reduceDIte, ↓reduceIte]
      have hblk : RepBlock128 (m0 ++ [v0] ++ [v1] ++ [v2]) Block.zero
          (.ptr (.tuple (List.map Value.type (List.replicate 16
            ((.tuple [.field 0, .field 0, .field 0, .field 0,
                      .field 0, .field 0, .field 0, .field 0]) : SourceValue F)))) m0.length) := by
        refine ⟨m0.length, ?_, ?_⟩
        · simp only [block128Ty, List.replicate, List.map, Value.type]
        · rw [(ext2.trans ext3).getElem?_eq List.getElem?_concat_length]
          congr 1
      exact .cons hblk List.getElem?_concat_length
        (.nil (ext3.getElem?_eq List.getElem?_concat_length))
    · -- blockNo < 128, Nil, blockNo ≠ 0
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      obtain rfl := stream_nil_inv hs ld
      have hne0 : blockNo ≠ 0 := fun h0 => hbnne (by simp [h0])
      have hlt128 : blockNo < 128 := by
        by_contra hge
        have : blockNo = 128 := by omega
        subst this; simp at hz; exact hne1 hz
      subst hm
      refine ⟨Heap.Extends.snoc _ _, _, inp,
        by simp only [List.length_nil, Nat.zero_min, Nat.cast_zero]; rfl, ?_,
        stream_mono (Heap.Extends.snoc _ _) (by simpa using hs)⟩
      rw [chunkBlocksModel.eq_def]
      simp only [ge_iff_le, show ¬ 128 ≤ blockNo by omega, ↓reduceDIte, hne0, ↓reduceIte]
      exact .nil List.getElem?_concat_length
    · -- blockNo < 128, Cons, Full
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      have hlt128 : blockNo < 128 := by
        by_contra hge
        have : blockNo = 128 := by omega
        subst this; simp at hz; exact hne1 hz
      have hl_ne : l ≠ [] := by
        rintro rfl
        cases hs with
        | nil hget =>
          simp [loadValue, hget, bind, Except.bind, pure, Except.pure] at ld
          cases ld
          exact hnonnil [] rfl rfl
      obtain ⟨extB, hblk⟩ := take_block128_refines hs evblk
      rcases hblk with ⟨_, _, hcon, _⟩ | ⟨hge128, blk, rest, hcon, hrepB, hsrest⟩
      · simp at hcon
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcon
      rcases hcon with ⟨rfl, rfl⟩
      obtain rfl := binop_add opadd
      rw [show (blockNo : F) + (1 : F) = ((blockNo + 1 : Nat) : F) by norm_cast] at evrec
      cases rem with
      | zero => omega
      | succ rem' =>
        obtain ⟨extR, tailV, remV, hrec, hrepT, hsrem⟩ :=
          take_chunk_blocks_refines rem' (by omega) hsrest evrec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrec
        rcases hrec with ⟨rfl, rfl, rfl⟩
        obtain rfl := binop_add oplen
        subst hm
        have hlenEq : (128 : F) + ((min (l.drop 128).length (128 * rem') : Nat) : F) =
            ((min l.length (128 * (rem' + 1)) : Nat) : F) := by
          rw [show (128 : F) = ((128 : Nat) : F) from rfl, ← Nat.cast_add]; congr 1; simp; omega
        rw [List.drop_drop, show 128 + 128 * rem' = 128 * (rem' + 1) by omega] at hsrem
        refine ⟨extB.trans (extR.trans (Heap.Extends.snoc _ _)), _, _, by rw [hlenEq], ?_,
          stream_mono (Heap.Extends.snoc _ _) hsrem⟩
        rw [chunkBlocksModel.eq_def]
        cases l with
        | nil => exact absurd rfl hl_ne
        | cons b0 lt =>
          simp only [ge_iff_le, show ¬ 128 ≤ blockNo by omega, ↓reduceDIte, hge128, ↓reduceIte]
          exact .cons (hrepB.mono (extR.trans (Heap.Extends.snoc _ _)))
            List.getElem?_concat_length (hrepT.mono (Heap.Extends.snoc _ _))
    · -- blockNo < 128, Cons, Short
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      have hlt128 : blockNo < 128 := by
        by_contra hge
        have : blockNo = 128 := by omega
        subst this; simp at hz; exact hne1 hz
      have hl_ne : l ≠ [] := by
        rintro rfl
        cases hs with
        | nil hget =>
          simp [loadValue, hget, bind, Except.bind, pure, Except.pure] at ld
          cases ld
          exact hnonnil [] rfl rfl
      obtain ⟨extB, hblk⟩ := take_block128_refines hs evblk
      rcases hblk with ⟨hlt128L, blk, hcon, hrepB⟩ | ⟨_, _, _, hcon, _, _⟩
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcon
        rcases hcon with ⟨rfl, rfl⟩
        subst hh' hm3 hm1 hm2
        have hremPos : 1 ≤ rem := by omega
        have hmin : min l.length (128 * rem) = l.length := by omega
        have hdrop : l.drop (128 * rem) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨extB.trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))),
          _, _, by rw [hmin], ?_, ?_⟩
        · rw [chunkBlocksModel.eq_def]
          cases l with
          | nil => exact absurd rfl hl_ne
          | cons b0 lt =>
            simp only [ge_iff_le, show ¬ 128 ≤ blockNo by omega, ↓reduceDIte,
              show ¬ 128 ≤ (b0 :: lt).length by omega, ↓reduceIte]
            exact .cons (hrepB.mono ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))))
              ((Heap.Extends.snoc _ _).getElem?_eq List.getElem?_concat_length)
              (.nil (((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).getElem?_eq List.getElem?_concat_length))
        · rw [hdrop]
          exact .nil List.getElem?_concat_length
      · simp at hcon

/-! ## `B2M16::compress_chunk_blocks` → `Cryptix.B2M16.hashLeaf` -/

/-- Pure chain mirror of `B2M16::compress_chunk_blocks` on a non-empty block list. -/
def compressBlocksModel (hd : Digest64) : List Block → Nat → Nat → Digest64
  | [], _, _ => hd
  | [blk], _, len => compress hd blk len.toUInt64 0 true
  | blk :: b2 :: rest, tPrev, len =>
    let tNext := tPrev + 128
    compressBlocksModel (compress hd blk tNext.toUInt64 0 false) (b2 :: rest) tNext len

private theorem u64_fromField_nat {n : Nat} (hn : n < 2 ^ 56) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::from_field" [.field (n : F)] h r h' cs) :
    r = u64W n.toUInt64 ∧ h' = h := by
  obtain ⟨hlt, hr, rfl⟩ := Refine.StarkVerifier.u64_from_field ev.erase
  have hval : ((n : F)).val = n := ZMod.val_natCast_of_lt (show n < 18446744069414584321 by omega)
  rw [hval] at hr
  refine ⟨?_, rfl⟩
  rw [hr]
  have hlt64 : n < 2 ^ 64 := by omega
  rw [show u64W n.toUInt64 = .tuple [bv (u64b n.toUInt64 0), bv (u64b n.toUInt64 1),
      bv (u64b n.toUInt64 2), bv (u64b n.toUInt64 3), bv (u64b n.toUInt64 4),
      bv (u64b n.toUInt64 5), bv (u64b n.toUInt64 6), bv (u64b n.toUInt64 7)] from u64v_eq _]
  have hn64 : n.toUInt64.toNat = n := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt64
  simp only [u64V, u64BytesOfNat, natV, bv, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4,
    u64b_5, u64b_6, u64b_7, hn64, Nat.div_div_eq_div_mul]

theorem compress_chunk_blocks_refines :
    ∀ (bs : List Block) {hd : Digest64} {tPrev len : Nat},
      tPrev + 128 * bs.length < 2 ^ 56 →
      {blksV r : SourceValue F} → {h h' : Heap F} → {cs : List (Call F)} →
      bs ≠ [] →
      RepBlockList h bs blksV →
      ObsFn W "B2M16::compress_chunk_blocks"
        [digest64V hd, blksV, .field (tPrev : F), u64W len.toUInt64] h r h' cs →
      r = digest64V (compressBlocksModel hd bs tPrev len) ∧ h' = h
  | [], _, _, _, _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | [blk], hd, tPrev, len, _, blksV, r, h, h', cs, _, hrep, ev => by
    obtain ⟨bv, tailV, hldC, hrepB, hrepT⟩ := hrep.load_cons
    rcases «B2M16::compress_chunk_blocks».obs ev with
      ⟨_, _, _, _, ld1, ld2, ld3, evc, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, ld1, ld2, hnonnil, _⟩
    · rw [hldC] at ld1; cases ld1
      rw [hrepB.load] at ld3; cases ld3
      rw [u64W_zero_tuple] at evc
      exact compress_refines (isLast := true) evc
    · rw [hldC] at ld1; cases ld1
      rw [hrepT.load_nil] at ld2; cases ld2
      exact absurd rfl (hnonnil [] rfl)
  | blk :: b2 :: rest, hd, tPrev, len, ht, blksV, r, h, h', cs, _, hrep, ev => by
    obtain ⟨bv, tailV, hldC, hrepB, hrepT⟩ := hrep.load_cons
    obtain ⟨_, _, hldT, _, _⟩ := hrepT.load_cons
    rcases «B2M16::compress_chunk_blocks».obs ev with
      ⟨_, _, _, _, ld1, ld2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, ld1, ld2, _, opadd, ld3, evff, evc, evrec, -⟩
    · rw [hldC] at ld1; cases ld1
      rw [hldT] at ld2; simp at ld2
    · rw [hldC] at ld1; cases ld1
      rw [hrepB.load] at ld3; cases ld3
      obtain rfl := binop_add opadd
      have hcast : (tPrev : F) + (128 : F) = ((tPrev + 128 : Nat) : F) := by norm_cast
      rw [hcast] at evff evrec
      obtain ⟨rfl, rfl⟩ := u64_fromField_nat (by simp at ht; omega) evff
      rw [u64W_zero_tuple] at evc
      obtain ⟨rfl, rfl⟩ := compress_refines (isLast := false) evc
      exact compress_chunk_blocks_refines (b2 :: rest) (by simp at ht ⊢; omega)
        (by simp) hrepT evrec

private theorem bytesBlock_take_eq (l : List UInt8) (k : Nat) (hk : 128 * k < 16384) :
    bytesBlock ⟨(l.drop (128 * k)).toArray⟩ 0 =
      bytesBlock ⟨(l.take 16384).toArray⟩ (128 * k) := by
  have hw : ∀ j (hj : j + 7 < 128),
      word64 ⟨(l.drop (128 * k)).toArray⟩ j = word64 ⟨(l.take 16384).toArray⟩ (128 * k + j) := by
    intro j hj
    rw [word64_of_list, word64_of_list]
    have hg : ∀ d (hd : d < 8), (l.drop (128 * k)).getD (j + d) 0 =
        (l.take 16384).getD (128 * k + (j + d)) 0 := by
      intro d hd
      have hlt : 128 * k + (j + d) < 16384 := by omega
      simp only [List.getD, List.getElem?_drop, List.getElem?_take, hlt, ↓reduceIte]
    have hg0 : (l.drop (128 * k)).getD j 0 = (l.take 16384).getD (128 * k + j) 0 := by
      simpa [Nat.add_zero] using hg 0 (by omega)
    rw [hg0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), hg 4 (by omega),
        hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
    simp only [Nat.add_assoc]
  unfold bytesBlock
  rw [show 0 + 8 = 8 from rfl, show 0 + 16 = 16 from rfl, show 0 + 24 = 24 from rfl,
      show 0 + 32 = 32 from rfl, show 0 + 40 = 40 from rfl, show 0 + 48 = 48 from rfl,
      show 0 + 56 = 56 from rfl, show 0 + 64 = 64 from rfl, show 0 + 72 = 72 from rfl,
      show 0 + 80 = 80 from rfl, show 0 + 88 = 88 from rfl, show 0 + 96 = 96 from rfl,
      show 0 + 104 = 104 from rfl, show 0 + 112 = 112 from rfl, show 0 + 120 = 120 from rfl,
      hw 0 (by omega), hw 8 (by omega), hw 16 (by omega),
      hw 24 (by omega), hw 32 (by omega), hw 40 (by omega), hw 48 (by omega),
      hw 56 (by omega), hw 64 (by omega), hw 72 (by omega), hw 80 (by omega),
      hw 88 (by omega), hw 96 (by omega), hw 104 (by omega), hw 112 (by omega),
      hw 120 (by omega), Nat.add_zero]

private theorem chunkBlocksModel_eq_ofFn :
    ∀ (rem blockNo : Nat), blockNo + rem = 128 → ∀ (l : List UInt8), l ≠ [] →
      chunkBlocksModel (l.drop (128 * blockNo)) blockNo =
        let chunk := l.take 16384
        if chunk.length ≤ 128 * blockNo then []
        else
          let n := (chunk.length - 128 * blockNo - 1) / 128
          List.ofFn (fun i : Fin (n + 1) => bytesBlock ⟨chunk.toArray⟩ (128 * (blockNo + i.val)))
  | 0, blockNo, hbn, l, _ => by
    have h128 : blockNo = 128 := by omega
    subst h128
    rw [chunkBlocksModel.eq_def]; simp only [ge_iff_le, Nat.le_refl, ↓reduceDIte]
    simp
  | rem + 1, blockNo, hbn, l, hne => by
    dsimp only
    have hlt128 : blockNo < 128 := by omega
    have hcl_eq : (l.take 16384).length = min l.length 16384 := by rw [List.length_take, Nat.min_comm]
    by_cases hle : l.length ≤ 128 * blockNo
    · have hcle : (l.take 16384).length ≤ 128 * blockNo := by omega
      have hdrop : l.drop (128 * blockNo) = [] := List.drop_eq_nil_of_le hle
      have hbn_ne0 : blockNo ≠ 0 := by
        intro h0; subst h0; simp at hle; exact hne hle
      rw [hdrop, chunkBlocksModel.eq_def]
      simp only [ge_iff_le, show ¬ 128 ≤ blockNo by omega, ↓reduceDIte, hbn_ne0, ↓reduceIte, hcle]
    · have hltC : 128 * blockNo < (l.take 16384).length := by omega
      have hnotle : ¬ (l.take 16384).length ≤ 128 * blockNo := by omega
      simp only [hnotle, ↓reduceIte]
      have hdrop_ne : l.drop (128 * blockNo) ≠ [] := by
        intro hemp
        have := List.eq_nil_iff_length_eq_zero.mp hemp
        simp at this; omega
      rw [chunkBlocksModel.eq_def]
      simp only [ge_iff_le, show ¬ 128 ≤ blockNo by omega, ↓reduceDIte]
      cases hdl : l.drop (128 * blockNo) with
      | nil => exact absurd hdl hdrop_ne
      | cons b0 bt =>
        have hlenD : (b0 :: bt).length = l.length - 128 * blockNo := by
          rw [← hdl, List.length_drop]
        have hblk : bytesBlock ⟨(b0 :: bt).toArray⟩ 0 =
            bytesBlock ⟨(l.take 16384).toArray⟩ (128 * blockNo) := by
          rw [← hdl]; exact bytesBlock_take_eq l blockNo (by omega)
        by_cases hfull : 128 ≤ (b0 :: bt).length
        · simp only [hfull, ↓reduceIte, hblk]
          have hdrop2 : (b0 :: bt).drop 128 = l.drop (128 * (blockNo + 1)) := by
            rw [← hdl, List.drop_drop, show 128 * blockNo + 128 = 128 * (blockNo + 1) by omega]
          rw [hdrop2, chunkBlocksModel_eq_ofFn rem (blockNo + 1) (by omega) l hne]
          dsimp only
          by_cases hle2 : (l.take 16384).length ≤ 128 * (blockNo + 1)
          · simp only [hle2, ↓reduceIte]
            have hn0 : ((l.take 16384).length - 128 * blockNo - 1) / 128 = 0 := by omega
            rw [hn0]; simp [List.ofFn_succ]
          · simp only [hle2, ↓reduceIte]
            have hnS : ((l.take 16384).length - 128 * blockNo - 1) / 128 =
                ((l.take 16384).length - 128 * (blockNo + 1) - 1) / 128 + 1 := by omega
            rw [hnS]
            conv_rhs => rw [List.ofFn_succ]
            congr 1
            apply List.ofFn_inj.mpr
            funext i
            simp only [Fin.val_succ, show blockNo + (i.val + 1) = blockNo + 1 + i.val by omega]
        · simp only [hfull, ↓reduceIte, hblk]
          have hn0 : ((l.take 16384).length - 128 * blockNo - 1) / 128 = 0 := by omega
          rw [hn0]; simp [List.ofFn_succ]

private theorem addCounter_small (a b : Nat) (hab : a + b < 2 ^ 64) :
    addCounter a.toUInt64 0 b.toUInt64 = ((a + b).toUInt64, 0) := by
  unfold addCounter
  dsimp only
  have ha : a.toUInt64.toNat = a := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb : b.toUInt64.toNat = b := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (a.toUInt64 + b.toUInt64).toNat = a + b := by
    rw [UInt64.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt hab
  have hadd : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [hsum]; simp only [UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt hab).symm
  have hnotlt : ¬ (a.toUInt64 + b.toUInt64 < a.toUInt64) := by
    intro hlt
    have : (a.toUInt64 + b.toUInt64).toNat < a.toUInt64.toNat := hlt
    omega
  simp only [hnotlt, ↓reduceIte]
  rw [hadd]

private theorem compressBlocksModel_ofFn (blockAt : Nat → Block) (len : Nat) (hlen : len ≤ 16384) :
    ∀ (n startIdx : Nat) (hd : Digest64),
      128 * (startIdx + n) < len →
      compressBlocksModel hd (List.ofFn fun i : Fin (n + 1) => blockAt (startIdx + i.val))
          (128 * startIdx) len =
        let (hPre, tLoPre, tHiPre) := chainBlocks hd blockAt (128 * startIdx).toUInt64 0 startIdx n
        let (tLoF, tHiF) := addCounter tLoPre tHiPre (len - 128 * (startIdx + n)).toUInt64
        compress hPre (blockAt (startIdx + n)) tLoF tHiF true
  | 0, startIdx, hd, hlt => by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.add_zero, compressBlocksModel,
      chainBlocks]
    rw [addCounter_small (128 * startIdx) (len - 128 * startIdx) (by omega)]
    rw [Nat.add_sub_cancel' (by omega)]
  | n + 1, startIdx, hd, hlt => by
    have hlist :
        List.ofFn (fun i : Fin (n + 1 + 1) => blockAt (startIdx + i.val)) =
          blockAt startIdx :: blockAt (startIdx + 1) ::
            List.ofFn (fun i : Fin n => blockAt (startIdx + 2 + i.val)) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 2
      apply List.ofFn_inj.mpr; funext i; congr 1; omega
    have htail :
        blockAt (startIdx + 1) :: List.ofFn (fun i : Fin n => blockAt (startIdx + 2 + i.val)) =
          List.ofFn (fun i : Fin (n + 1) => blockAt (startIdx + 1 + i.val)) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      apply List.ofFn_inj.mpr; funext i; congr 1; omega
    rw [hlist, compressBlocksModel, htail]
    have hstep : 128 * startIdx + 128 = 128 * (startIdx + 1) := by omega
    rw [hstep]
    have ih := compressBlocksModel_ofFn blockAt len hlen n (startIdx + 1)
      (compress hd (blockAt startIdx) (128 * (startIdx + 1)).toUInt64 0 false) (by omega)
    rw [ih]
    conv_rhs => unfold chainBlocks
    rw [show (128 : UInt64) = (128 : Nat).toUInt64 from rfl,
        addCounter_small (128 * startIdx) 128 (by omega), hstep]
    simp only [show startIdx + 1 + n = startIdx + (n + 1) by omega]

private theorem compressBlocksModel_eq_hashLeaf (l : List UInt8) (chunkIdx : UInt64) (isRoot : Bool) :
    let chunk : ByteArray := ⟨(l.take 16384).toArray⟩
    compressBlocksModel
        (initState512 (leafSalt chunkIdx (min l.length 16384).toUInt32 isRoot)
          DomainTag.ixB2mLeaf.personal)
        (chunkBlocksModel l 0) 0 (min l.length 16384) =
      hashLeaf chunk chunkIdx isRoot := by
  dsimp only
  have hsz : (⟨(l.take 16384).toArray⟩ : ByteArray).size = min l.length 16384 := by
    simp [ByteArray.size, Nat.min_comm]
  unfold hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  rw [hsz]
  cases l with
  | nil =>
    simp only [List.length_nil, Nat.zero_min, ↓reduceIte, chunkBlocksModel.eq_def, ge_iff_le,
      show ¬ (128 ≤ 0) by omega, ↓reduceDIte, compressBlocksModel]
    rfl
  | cons b0 bt =>
    have hne : b0 :: bt ≠ [] := by simp
    have hpos : min (b0 :: bt).length 16384 ≠ 0 := by simp
    have hcb := chunkBlocksModel_eq_ofFn 128 0 rfl (b0 :: bt) hne
    have hlenT : ((b0 :: bt).take 16384).length = min (b0 :: bt).length 16384 := by
      rw [List.length_take, Nat.min_comm]
    simp only [Nat.mul_zero, List.drop_zero, hlenT, Nat.le_zero, hpos, ↓reduceIte,
      Nat.sub_zero, Nat.zero_add] at hcb
    rw [hcb]
    simp only [hpos, ↓reduceIte]
    have hmod := compressBlocksModel_ofFn
      (fun i => bytesBlock ⟨((b0 :: bt).take 16384).toArray⟩ (128 * i))
      (min (b0 :: bt).length 16384) (Nat.min_le_right _ _)
      ((min (b0 :: bt).length 16384 - 1) / 128) 0
      (initState512 (leafSalt chunkIdx (min (b0 :: bt).length 16384).toUInt32 isRoot)
        DomainTag.ixB2mLeaf.personal)
      (by omega)
    simpa only [Nat.mul_zero, Nat.zero_add, Fin.val_cast,
      show (0 : Nat).toUInt64 = 0 from rfl] using hmod

/-! ## CV stack and `B2M16::{merge_stack, fold_stack, hash_chunks, hash, bytes_to_addr}` -/

/-- Pointer target type of `B2M16::DigestRef = &[[Field; 8]; 8]`. -/
abbrev digest64Ty : Aiur.Ty := .tuple (List.replicate 8 (.tuple (List.replicate 8 .field)))

theorem digest64V_type (d : Digest64) : Value.type (digest64V d) = digest64Ty := by
  simp only [digest64V, Value.type, u64W_type, digest64Ty, List.map, List.replicate]

/-- A deployed `B2M16::DigestRef` pointing in heap `h` to `d : Digest64`. -/
def RepDigest64 (h : Heap F) (d : Digest64) (v : SourceValue F) : Prop :=
  ∃ idx, v = .ptr digest64Ty idx ∧ h[idx]? = some (digest64V d)

private theorem repDigest64_snoc (h : Heap F) (d : Digest64) :
    RepDigest64 (h ++ [digest64V d]) d (.ptr (Value.type (digest64V d)) h.length) :=
  ⟨h.length, by rw [digest64V_type], List.getElem?_concat_length⟩

theorem RepDigest64.mono {h₁ h₂ : Heap F} {d : Digest64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepDigest64 h₁ d v) : RepDigest64 h₂ d v := by
  obtain ⟨idx, rfl, hg⟩ := r
  exact ⟨idx, rfl, ext.getElem?_eq hg⟩

theorem RepDigest64.load {h : Heap F} {d : Digest64} {v : SourceValue F}
    (r : RepDigest64 h d v) : loadValue h v = .ok (digest64V d) := by
  obtain ⟨idx, rfl, hg⟩ := r
  simp [loadValue, hg, digest64V_type, bind, Except.bind, pure, Except.pure]

/-- A deployed `B2M16::CvStack` representing a list of `(height, cv)` entries. -/
inductive RepCvStack (h : Heap F) : List (Nat × Digest64) → SourceValue F → Prop where
  | nil {idx : Nat} :
      h[idx]? = some (.construct "B2M16::CvStackNode" "Nil" []) →
      RepCvStack h [] (.ptr (.enum "B2M16::CvStackNode") idx)
  | push {idx : Nat} {ht : Nat} {cv : Digest64} {cvV restV : SourceValue F}
      {st : List (Nat × Digest64)} :
      ht < 64 →
      RepDigest64 h cv cvV →
      h[idx]? = some (.construct "B2M16::CvStackNode" "Push" [.field (ht : F), cvV, restV]) →
      RepCvStack h st restV →
      RepCvStack h ((ht, cv) :: st) (.ptr (.enum "B2M16::CvStackNode") idx)

theorem RepCvStack.mono {h₁ h₂ : Heap F} {st : List (Nat × Digest64)} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepCvStack h₁ st v) : RepCvStack h₂ st v := by
  induction r with
  | nil hg => exact .nil (ext.getElem?_eq hg)
  | push hlt hcv hg _ ih => exact .push hlt (hcv.mono ext) (ext.getElem?_eq hg) ih

private theorem RepCvStack.load_nil {h : Heap F} {v : SourceValue F}
    (r : RepCvStack h [] v) :
    loadValue h v = .ok (.construct "B2M16::CvStackNode" "Nil" []) := by
  cases r with
  | nil hg => simp [loadValue, hg, bind, Except.bind, pure, Except.pure]

private theorem RepCvStack.load_push {h : Heap F} {ht : Nat} {cv : Digest64}
    {st : List (Nat × Digest64)} {v : SourceValue F} (r : RepCvStack h ((ht, cv) :: st) v) :
    ∃ cvV restV,
      ht < 64 ∧
      loadValue h v = .ok (.construct "B2M16::CvStackNode" "Push" [.field (ht : F), cvV, restV]) ∧
      RepDigest64 h cv cvV ∧ RepCvStack h st restV := by
  cases r with
  | push hlt hcv hg hr =>
    exact ⟨_, _, hlt, by simp [loadValue, hg, bind, Except.bind, pure, Except.pure],
      hcv, hr⟩

/-- Height-annotated binary-tree CV stack invariant over `[0 .. r * 2^k)` (`k < 64`, `r < 2^(64 - k)`). -/
def CvStackModel (bytes : ByteArray) (k r : Nat) (st : List (Nat × Digest64)) : Prop :=
  if _h0 : r = 0 then
    st = []
  else if r % 2 = 0 then
    CvStackModel bytes (k + 1) (r / 2) st
  else
    ∃ rest, st = (k, b2m16NodeTree bytes ((r - 1) * 2 ^ k) (2 ^ k) false) :: rest ∧
      CvStackModel bytes (k + 1) (r / 2) rest
termination_by r
decreasing_by all_goals omega

private theorem CvStackModel_to_BinStackRep (bytes : ByteArray) :
    ∀ (k r : Nat) (st : List (Nat × Digest64)),
      CvStackModel bytes k r st → BinStackRep bytes 0 k r (st.map Prod.snd)
  | k, r, st, hm => by
    by_cases h0 : r = 0
    · subst h0
      rw [CvStackModel.eq_def] at hm; simp only [↓reduceDIte] at hm; subst hm
      rw [BinStackRep.eq_def]; simp
    · by_cases he : r % 2 = 0
      · rw [CvStackModel.eq_def] at hm; simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hm
        rw [BinStackRep.eq_def]; simp only [h0, ↓reduceDIte, he, ↓reduceIte]
        exact CvStackModel_to_BinStackRep bytes (k + 1) (r / 2) st hm
      · rw [CvStackModel.eq_def] at hm; simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hm
        obtain ⟨rest, rfl, hrest⟩ := hm
        rw [BinStackRep.eq_def]; simp only [h0, ↓reduceDIte, he, ↓reduceIte]
        exact ⟨_, rest.map Prod.snd, rfl, by simp,
          CvStackModel_to_BinStackRep bytes (k + 1) (r / 2) rest hrest⟩
termination_by _ r _ _ => r
decreasing_by all_goals omega

private theorem CvStackModel_height_ge (bytes : ByteArray) :
    ∀ (k r : Nat) (st : List (Nat × Digest64)) (ht : Nat) (cv : Digest64),
      CvStackModel bytes k r st → (ht, cv) ∈ st → k ≤ ht
  | k, r, st, ht, cv, hm, hmem => by
    by_cases h0 : r = 0
    · subst h0; rw [CvStackModel.eq_def] at hm; simp only [↓reduceDIte] at hm; subst hm; simp at hmem
    · by_cases he : r % 2 = 0
      · rw [CvStackModel.eq_def] at hm; simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hm
        have := CvStackModel_height_ge bytes (k + 1) (r / 2) st ht cv hm hmem
        omega
      · rw [CvStackModel.eq_def] at hm; simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hm
        obtain ⟨rest, rfl, hrest⟩ := hm
        rcases List.mem_cons.mp hmem with hhead | htail
        · have := Prod.mk.inj hhead; omega
        · have := CvStackModel_height_ge bytes (k + 1) (r / 2) rest ht cv hrest htail
          omega
termination_by _ r _ _ _ _ _ => r
decreasing_by all_goals omega

theorem merge_stack_refines (bytes : ByteArray) :
    ∀ (st : List (Nat × Digest64)) {k r : Nat}, k < 64 → r + 1 < 2 ^ (64 - k) →
      {stV cvV res : SourceValue F} → {h h' : Heap F} → {cs : List (Call F)} →
      CvStackModel bytes k r st →
      RepCvStack h st stV →
      RepDigest64 h (b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false) cvV →
      ObsFn W "B2M16::merge_stack" [stV, .field (k : F), cvV] h res h' cs →
      Heap.Extends h h' ∧ ∃ st', CvStackModel bytes k (r + 1) st' ∧ RepCvStack h' st' res
  | [], k, r, hk, hr, stV, cvV, res, h, h', cs, hmod, hst, hcv, ev => by
    have hr0 : r = 0 := by
      by_contra hne
      have hge : ∀ k' r', r' ≠ 0 → ¬ CvStackModel bytes k' r' [] := by
        intro k' r'
        induction r' using Nat.strongRecOn generalizing k' with
        | ind r' ih =>
          intro hr' hnil
          by_cases he : r' % 2 = 0
          · rw [CvStackModel.eq_def] at hnil; simp only [hr', ↓reduceDIte, he, ↓reduceIte] at hnil
            exact ih (r' / 2) (by omega) (k' + 1) (by omega) hnil
          · rw [CvStackModel.eq_def] at hnil; simp only [hr', ↓reduceDIte, he, ↓reduceIte] at hnil
            obtain ⟨_, hbad, _⟩ := hnil; cases hbad
      exact hge k r hne hmod
    subst hr0
    rcases «B2M16::merge_stack».obs ev with
      ⟨ld, rfl, hm, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩ |
      ⟨_, _, _, _, _, _, _, ld, _⟩
    · subst hm
      refine ⟨Heap.Extends.snoc _ _, [(k, b2m16NodeTree bytes (0 * 2 ^ k) (2 ^ k) false)], ?_, ?_⟩
      · rw [CvStackModel.eq_def]; simp only [show (0 + 1) ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
        refine ⟨[], rfl, ?_⟩
        rw [CvStackModel.eq_def]; simp
      · exact .push hk (hcv.mono (Heap.Extends.snoc _ _)) List.getElem?_concat_length
          (hst.mono (Heap.Extends.snoc _ _))
    · rw [hst.load_nil] at ld; simp at ld
    · rw [hst.load_nil] at ld; simp at ld
  | (topH, topCv) :: rest, k, r, hk, hr, stV, cvV, res, h, h', cs, hmod, hst, hcv, ev => by
    obtain ⟨topCvV, restV, htopLt, hldPush, hrepTop, hrepRest⟩ := hst.load_push
    have hr_ne0 : r ≠ 0 := by
      intro h0; subst h0; rw [CvStackModel.eq_def] at hmod; simp at hmod
    rcases «B2M16::merge_stack».obs ev with
      ⟨ld, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ld, opsub, evz, evni, ldt, ldc, evcp, opadd, hm, evrec, -⟩ |
      ⟨_, _, _, _, _, _, _, ld, opsub, evz, hne1, rfl, hm, -⟩
    · rw [hldPush] at ld; simp at ld
    · -- topH == k: pop, merge, recurse on rest with height k + 1
      rw [hldPush] at ld; cases ld
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      have hsub0 : (topH : F) - (k : F) = 0 := by
        by_contra hc; simp [hc] at hz
      have htopEq : topH = k :=
        natCast_inj_f (by omega) (by omega) (sub_eq_zero.mp hsub0)
      subst topH
      have hodd : r % 2 ≠ 0 := by
        intro he
        rw [CvStackModel.eq_def] at hmod; simp only [hr_ne0, ↓reduceDIte, he, ↓reduceIte] at hmod
        have := CvStackModel_height_ge bytes (k + 1) (r / 2) ((k, topCv) :: rest) k topCv hmod (by simp)
        omega
      rw [CvStackModel.eq_def] at hmod; simp only [hr_ne0, ↓reduceDIte, hodd, ↓reduceIte] at hmod
      obtain ⟨rest', hcons, hrestMod⟩ := hmod
      simp only [List.cons.injEq, Prod.mk.injEq] at hcons
      rcases hcons with ⟨⟨_, rfl⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := node_init_nonroot_refines evni
      rw [hrepTop.load] at ldt; cases ldt
      rw [hcv.load] at ldc; cases ldc
      obtain ⟨rfl, rfl⟩ := compress_pair_refines evcp
      obtain rfl := binop_add opadd
      subst hm
      have hmergeEq :
          compress (initState512 (nodeSalt false) DomainTag.ixB2mNode.personal)
            (Cryptix.CertiBlake2b.pair64Block
              (b2m16NodeTree bytes ((r - 1) * 2 ^ k) (2 ^ k) false)
              (b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false)) 128 0 true =
          b2m16NodeTree bytes ((r / 2) * 2 ^ (k + 1)) (2 ^ (k + 1)) false := by
        change hashNode (b2m16NodeTree bytes ((r - 1) * 2 ^ k) (2 ^ k) false)
          (b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false) false = _
        have hsub : (r - 1) * 2 ^ k = (r / 2) * 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]
          have hreq : r - 1 = (r / 2) * 2 := by omega
          rw [hreq]
        have hadd : (r - 1) * 2 ^ k + 2 ^ k = r * 2 ^ k := by
          cases r with | zero => omega | succ r' => simp [Nat.succ_mul]
        rw [← hadd, hsub, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega]
        exact (b2m16NodeTree_split_lt64 bytes ((r / 2) * (2 ^ k + 2 ^ k)) k (2 ^ k) false
          hk (Nat.two_pow_pos k) (Nat.le_refl _)).symm
      rw [hmergeEq] at evrec
      have hk1 : k + 1 < 64 := by
        by_contra hge
        have hk63 : k = 63 := by omega
        subst hk63; simp at hr; omega
      have hr1 : r / 2 + 1 < 2 ^ (64 - (k + 1)) := by
        have : 64 - k = (64 - (k + 1)) + 1 := by omega
        rw [this, Nat.pow_succ] at hr; omega
      have hcast : (k : F) + (1 : F) = ((k + 1 : Nat) : F) := by norm_cast
      rw [hcast] at evrec
      obtain ⟨extR, st', hst'Mod, hst'Rep⟩ :=
        merge_stack_refines bytes rest hk1 hr1 hrestMod
          (hrepRest.mono (Heap.Extends.snoc _ _)) (repDigest64_snoc _ _) evrec
      refine ⟨(Heap.Extends.snoc _ _).trans extR, st', ?_, hst'Rep⟩
      rw [CvStackModel.eq_def]; simp only [show r + 1 ≠ 0 by omega, ↓reduceDIte,
        show (r + 1) % 2 = 0 by omega, ↓reduceIte]
      have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
      rw [hdiv]; exact hst'Mod
    · -- topH ≠ k: push on top
      rw [hldPush] at ld; cases ld
      obtain rfl := binop_sub opsub
      obtain ⟨hz, rfl⟩ := fields_isZero_k' evz
      have hne : topH ≠ k := by
        intro heq; subst heq; simp at hz; exact hne1 hz
      have heven : r % 2 = 0 := by
        by_contra hodd
        rw [CvStackModel.eq_def] at hmod; simp only [hr_ne0, ↓reduceDIte, hodd, ↓reduceIte] at hmod
        obtain ⟨_, hcons, _⟩ := hmod
        simp only [List.cons.injEq, Prod.mk.injEq] at hcons
        exact hne hcons.1.1
      rw [CvStackModel.eq_def] at hmod; simp only [hr_ne0, ↓reduceDIte, heven, ↓reduceIte] at hmod
      subst hm
      refine ⟨Heap.Extends.snoc _ _, (k, b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false) :: (topH, topCv) :: rest, ?_, ?_⟩
      · rw [CvStackModel.eq_def]; simp only [show r + 1 ≠ 0 by omega, ↓reduceDIte,
          show ¬ (r + 1) % 2 = 0 by omega, ↓reduceIte]
        have hdiv : (r + 1) / 2 = r / 2 := by omega
        rw [hdiv]
        exact ⟨(topH, topCv) :: rest, by simp, hmod⟩
      · exact .push hk (hcv.mono (Heap.Extends.snoc _ _)) List.getElem?_concat_length
          (hst.mono (Heap.Extends.snoc _ _))

theorem fold_stack_refines :
    ∀ (st : List (Nat × Digest64)) {acc : Digest64} {stV accV res : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      st ≠ [] →
      RepCvStack h st stV →
      RepDigest64 h acc accV →
      ObsFn W "B2M16::fold_stack" [stV, accV] h res h' cs →
      Heap.Extends h h' ∧
      res = digest64V (match st.map Prod.snd with
        | [] => acc
        | left :: rest => finalizeStack64D acc left rest)
  | [], _, _, _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | [(_, leftCv)], acc, stV, accV, res, h, h', cs, _, hst, hacc, ev => by
    obtain ⟨leftV, restV, _, hldP, hrepL, hrepR⟩ := hst.load_push
    rcases «B2M16::fold_stack».obs ev with
      ⟨ld, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ld1, ld2, evnr, ldl, lda, evcp, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ld1, ld2, hnonnil, _⟩
    · rw [hldP] at ld; simp at ld
    · rw [hldP] at ld1; cases ld1
      obtain ⟨rfl, rfl⟩ := node_init_root_refines evnr
      rw [hrepL.load] at ldl; cases ldl
      rw [hacc.load] at lda; cases lda
      obtain ⟨rfl, rfl⟩ := compress_pair_refines evcp
      exact ⟨Heap.Extends.refl _, rfl⟩
    · rw [hldP] at ld1; cases ld1
      rw [hrepR.load_nil] at ld2; cases ld2
      exact absurd rfl (hnonnil [] rfl)
  | (_, leftCv) :: (h2, c2) :: rest, acc, stV, accV, res, h, h', cs, _, hst, hacc, ev => by
    obtain ⟨leftV, restV, _, hldP, hrepL, hrepR⟩ := hst.load_push
    obtain ⟨_, _, _, hldR, _, _⟩ := hrepR.load_push
    rcases «B2M16::fold_stack».obs ev with
      ⟨ld, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ld1, ld2, _⟩ |
      ⟨_, _, _, _, _, mv, _, _, _, _, _, _, _, _,
        ld1, ld2, _, evnn, ldl, lda, evcp, hm, evrec, -⟩
    · rw [hldP] at ld; simp at ld
    · rw [hldP] at ld1; cases ld1
      rw [hldR] at ld2; simp at ld2
    · rw [hldP] at ld1; cases ld1
      obtain ⟨rfl, rfl⟩ := node_init_nonroot_refines evnn
      rw [hrepL.load] at ldl; cases ldl
      rw [hacc.load] at lda; cases lda
      obtain ⟨rfl, rfl⟩ := compress_pair_refines evcp
      subst hm
      have hrepM : RepDigest64 (mv ++ [digest64V (hashNode leftCv acc false)])
          (hashNode leftCv acc false)
          (.ptr (Value.type (digest64V (hashNode leftCv acc false))) mv.length) :=
        ⟨mv.length, by rw [digest64V_type], List.getElem?_concat_length⟩
      obtain ⟨extR, hres⟩ := fold_stack_refines ((h2, c2) :: rest) (by simp)
        (hrepR.mono (Heap.Extends.snoc _ _)) hrepM evrec
      exact ⟨(Heap.Extends.snoc _ _).trans extR, hres⟩

private theorem byteArray_extract_drop_take (full : List UInt8) (chunkIdx : Nat) :
    (⟨full.toArray⟩ : ByteArray).extract (chunkIdx * 16384)
      (chunkIdx * 16384 + chunkLen full.length chunkIdx) =
      ⟨((full.drop (chunkIdx * 16384)).take 16384).toArray⟩ := by
  have hex : ∀ (a b : ByteArray), a.size = b.size →
      (∀ i (h1 : i < a.size) (h2 : i < b.size), a[i]'h1 = b[i]'h2) → a = b := by
    intro ⟨a⟩ ⟨b⟩ hsz hget
    congr 1
    exact Array.ext hsz (fun i h1 h2 => hget i h1 h2)
  have hcl : chunkLen full.length chunkIdx = min 16384 (full.length - chunkIdx * 16384) := by
    unfold chunkLen chunkSize
    dsimp only
    split_ifs <;> omega
  apply hex
  · rw [ByteArray.size_extract]
    simp only [ByteArray.size, List.size_toArray, List.length_take, List.length_drop, hcl]
    omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract]
    have hlt : chunkIdx * 16384 + i < full.length := by
      simp only [ByteArray.size, List.size_toArray, List.length_take, List.length_drop] at h2
      omega
    change full.toArray[chunkIdx * 16384 + i]'(by simpa using hlt) =
      ((full.drop (chunkIdx * 16384)).take 16384).toArray[i]'h2
    simp only [List.getElem_toArray, List.getElem_take, List.getElem_drop]

private theorem hash_chunks_refines_aux (full : List UInt8) (hfull : full.length < 2 ^ 56) :
    ∀ (bound chunkIdx : Nat) (st : List (Nat × Digest64))
      {inpV stV res : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      (full.drop (chunkIdx * 16384)).length ≤ bound →
      (chunkIdx = 0 ∨ full.drop (chunkIdx * 16384) ≠ []) →
      chunkIdx * 16384 ≤ full.length →
      CvStackModel ⟨full.toArray⟩ 0 chunkIdx st →
      RepCvStack h st stV →
      Stream h (full.drop (chunkIdx * 16384)) inpV →
      ObsFn W "B2M16::hash_chunks" [inpV, u64W chunkIdx.toUInt64, stV] h res h' cs →
      Heap.Extends h h' ∧ res = digest64V (root ⟨full.toArray⟩)
  | bound, chunkIdx, st, inpV, stV, res, h, h', cs, hbd, hvalid, hleF, hmod, hst, hs, ev => by
    have hidxLt64 : chunkIdx < 2 ^ 64 := by omega
    have hidx64 : chunkIdx.toUInt64.toNat = chunkIdx := by
      simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hidxLt64
    have hidxZ : (chunkIdx.toUInt64 = 0) ↔ (chunkIdx = 0) := by
      constructor
      · intro h0; have := congrArg UInt64.toNat h0; rw [hidx64] at this; exact this
      · intro h0; subst h0; rfl
    have hchunkEq :
        (⟨((full.drop (chunkIdx * 16384)).take 16384).toArray⟩ : ByteArray) =
        (⟨full.toArray⟩ : ByteArray).extract (chunkIdx * 16384)
          (chunkIdx * 16384 + chunkLen full.length chunkIdx) :=
      (byteArray_extract_drop_take full chunkIdx).symm
    have hblks_ne : chunkBlocksModel (full.drop (chunkIdx * 16384)) 0 ≠ [] := by
      rw [chunkBlocksModel.eq_def]
      simp only [ge_iff_le, show ¬ 128 ≤ 0 by omega, ↓reduceDIte]
      cases full.drop (chunkIdx * 16384) with
      | nil => simp
      | cons _ _ => split_ifs <;> simp
    have hblks_len : (chunkBlocksModel (full.drop (chunkIdx * 16384)) 0).length ≤ 128 := by
      cases hrem : full.drop (chunkIdx * 16384) with
      | nil => rw [chunkBlocksModel.eq_def]; simp
      | cons b0 bt =>
        have hcb := chunkBlocksModel_eq_ofFn 128 0 rfl (b0 :: bt) (by simp)
        have hlenT : ((b0 :: bt).take 16384).length = min (b0 :: bt).length 16384 := by
          rw [List.length_take, Nat.min_comm]
        simp only [Nat.mul_zero, List.drop_zero, hlenT, Nat.le_zero,
          show ¬ min (b0 :: bt).length 16384 = 0 by simp, ↓reduceIte, Nat.sub_zero, Nat.zero_add] at hcb
        rw [hcb, List.length_ofFn]; omega
    rcases «B2M16::hash_chunks».obs ev with
      ⟨m0, _, _, _, _, mseg, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        evtb, hseg, evz, opsub, opmul, evff, evli, evcc, rfl, rfl, -⟩ |
      ⟨m0, _, _, _, _, mseg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        evtb, hseg, evz, opsub, opmul, evff, evli, evcc, hne1, hm, evfs, -⟩ |
      ⟨m0, _, _, _, _, vhm, mseg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        evtb, hseg, evz, opsub, opmul, evff, evli, evcc, hne0, hm, evms, evws, evrec, -⟩
    · -- has_more = 0, is_first = 1 (single chunk root)
      obtain ⟨extT, blksV, restV, htb, hrepB, hsrest⟩ :=
        take_chunk_blocks_refines 128 rfl hs evtb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htb
      rcases htb with ⟨rfl, rfl, rfl⟩
      have hsegNil : (full.drop (chunkIdx * 16384)).drop (128 * 128) = [] ∧ mseg = m0 := by
        cases hseg with
        | Nil ld _ hmeq _ => exact ⟨stream_nil_inv hsrest ld, hmeq⟩
        | other _ _ _ hbad _ _ => cases hbad
      rcases hsegNil with ⟨hremEmpty, rfl⟩
      obtain ⟨hz, rfl⟩ := u64_isZero_k evz
      have hci0 : chunkIdx = 0 := by
        by_contra hc
        have h0 : chunkIdx.toUInt64 ≠ 0 := fun h => hc (hidxZ.mp h)
        simp [h0] at hz
      subst hci0
      obtain rfl := binop_sub opsub
      obtain rfl := binop_mul opmul
      obtain ⟨rfl, rfl⟩ := u64_fromField_nat (by omega) evff
      have hmul1 : (1 : F) * ((1 : F) - (0 : F)) = (if true then 1 else 0) := by simp
      rw [hmul1] at evli
      obtain ⟨rfl, rfl⟩ := leaf_init_refines (len := min (full.drop (0 * 16384)).length 16384)
        (isRoot := true) (by omega) evli
      obtain ⟨rfl, rfl⟩ := compress_chunk_blocks_refines _ (tPrev := 0) (by omega) hblks_ne hrepB evcc
      have hlen16 : full.length ≤ 16384 := by
        have := List.eq_nil_iff_length_eq_zero.mp hremEmpty
        simp at this; omega
      have hcc1 : chunkCount full.length = 1 := by
        unfold chunkCount chunkSize
        split_ifs <;> omega
      refine ⟨extT, ?_⟩
      rw [compressBlocksModel_eq_hashLeaf, hchunkEq, root_eq_b2m16NodeTree]
      simp only [ByteArray.size, List.size_toArray, hcc1]
      rw [b2m16NodeTree_one]
      rfl
    · -- has_more = 0, is_first ≠ 1 (final chunk, N >= 2)
      obtain ⟨extT, blksV, restV, htb, hrepB, hsrest⟩ :=
        take_chunk_blocks_refines 128 rfl hs evtb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htb
      rcases htb with ⟨rfl, rfl, rfl⟩
      have hsegNil : (full.drop (chunkIdx * 16384)).drop (128 * 128) = [] ∧ mseg = m0 := by
        cases hseg with
        | Nil ld _ hmeq _ => exact ⟨stream_nil_inv hsrest ld, hmeq⟩
        | other _ _ _ hbad _ _ => cases hbad
      rcases hsegNil with ⟨hremEmpty, rfl⟩
      obtain ⟨hz, rfl⟩ := u64_isZero_k evz
      have hciNe0 : chunkIdx ≠ 0 := by
        intro h0; subst h0; simp at hz; exact hne1 hz
      have hciU64Ne0 : chunkIdx.toUInt64 ≠ 0 := fun h => hciNe0 (hidxZ.mp h)
      simp only [hciU64Ne0, ↓reduceIte] at hz
      subst hz
      obtain rfl := binop_sub opsub
      obtain rfl := binop_mul opmul
      obtain ⟨rfl, rfl⟩ := u64_fromField_nat (by omega) evff
      have hmul0 : (0 : F) * ((1 : F) - (0 : F)) = (if false then 1 else 0) := by simp
      rw [hmul0] at evli
      obtain ⟨rfl, rfl⟩ := leaf_init_refines (len := min (full.drop (chunkIdx * 16384)).length 16384)
        (isRoot := false) (by omega) evli
      obtain ⟨rfl, rfl⟩ := compress_chunk_blocks_refines _ (tPrev := 0) (by omega) hblks_ne hrepB evcc
      subst hm
      have hremNe : full.drop (chunkIdx * 16384) ≠ [] := hvalid.resolve_left hciNe0
      have hremPos : 0 < (full.drop (chunkIdx * 16384)).length := List.length_pos_of_ne_nil hremNe
      have hremLe : (full.drop (chunkIdx * 16384)).length ≤ 16384 := by
        have := List.eq_nil_iff_length_eq_zero.mp hremEmpty
        simp at this ⊢; omega
      have hcc : chunkCount full.length = chunkIdx + 1 := by
        unfold chunkCount chunkSize
        simp at hremPos hremLe
        split_ifs <;> omega
      have hstRep64 : StackRep64 ⟨full.toArray⟩ chunkIdx (st.map Prod.snd) := by
        refine ⟨st.map Prod.snd, [], by simp, ?_, ?_⟩
        · rw [Nat.div_eq_of_lt hidxLt64, Nat.zero_mul, Nat.mod_eq_of_lt hidxLt64]
          exact CvStackModel_to_BinStackRep ⟨full.toArray⟩ 0 chunkIdx st hmod
        · rw [Nat.div_eq_of_lt hidxLt64]; rfl
      have hstNe : st ≠ [] := by
        intro hnil; subst hnil
        have := StackRep64_finalize ⟨full.toArray⟩ chunkIdx [] hstRep64
        exact hciNe0 this
      have hcvEq :
          compressBlocksModel
              (initState512 (leafSalt chunkIdx.toUInt64
                (min (full.drop (chunkIdx * 16384)).length 16384).toUInt32 false)
                DomainTag.ixB2mLeaf.personal)
              (chunkBlocksModel (full.drop (chunkIdx * 16384)) 0)
              0 (min (full.drop (chunkIdx * 16384)).length 16384) =
          b2m16NodeTree ⟨full.toArray⟩ chunkIdx 1 false := by
        rw [compressBlocksModel_eq_hashLeaf, hchunkEq, b2m16NodeTree_one]; rfl
      rw [hcvEq] at evfs
      obtain ⟨extF, hres⟩ := fold_stack_refines st hstNe
        (hst.mono (extT.trans (Heap.Extends.snoc _ _))) (repDigest64_snoc _ _) evfs
      refine ⟨extT.trans ((Heap.Extends.snoc _ _).trans extF), ?_⟩
      rw [hres, root_eq_b2m16NodeTree]
      simp only [ByteArray.size, List.size_toArray, hcc]
      have hfin := StackRep64_finalize ⟨full.toArray⟩ chunkIdx (st.map Prod.snd) hstRep64
      cases hstMap : st.map Prod.snd with
      | nil => simp [hstNe] at hstMap
      | cons left restS =>
        rw [hstMap] at hfin
        dsimp only at hfin ⊢
        rw [hfin]
    · -- has_more = 1: merge chunk CV onto stack and recurse on chunkIdx + 1
      obtain ⟨extT, blksV, restV, htb, hrepB, hsrest⟩ :=
        take_chunk_blocks_refines 128 rfl hs evtb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htb
      rcases htb with ⟨rfl, rfl, rfl⟩
      have hsegOne :
          (full.drop (chunkIdx * 16384)).drop (128 * 128) ≠ [] ∧ vhm = .field 1 ∧ mseg = m0 := by
        cases hseg with
        | Nil _ hr0 _ _ => exact absurd hr0 hne0
        | other _ ld hnonnil hvhm hmeq _ =>
          refine ⟨?_, hvhm, hmeq⟩
          intro hemp
          rw [hemp] at hsrest
          cases hsrest with
          | nil hg =>
            simp [loadValue, hg, bind, Except.bind, pure, Except.pure] at ld
            cases ld
            exact hnonnil [] rfl rfl
      rcases hsegOne with ⟨hremMore, rfl, rfl⟩
      obtain ⟨hz, rfl⟩ := u64_isZero_k evz
      subst hz
      obtain rfl := binop_sub opsub
      obtain rfl := binop_mul opmul
      obtain ⟨rfl, rfl⟩ := u64_fromField_nat (by omega) evff
      have hmul0 : (if chunkIdx.toUInt64 = 0 then (1 : F) else 0) * ((1 : F) - 1) =
          (if false then 1 else 0) := by simp
      rw [hmul0] at evli
      obtain ⟨rfl, rfl⟩ := leaf_init_refines (len := min (full.drop (chunkIdx * 16384)).length 16384)
        (isRoot := false) (by omega) evli
      obtain ⟨rfl, rfl⟩ := compress_chunk_blocks_refines _ (tPrev := 0) (by omega) hblks_ne hrepB evcc
      subst hm
      have hcvEq :
          compressBlocksModel
              (initState512 (leafSalt chunkIdx.toUInt64
                (min (full.drop (chunkIdx * 16384)).length 16384).toUInt32 false)
                DomainTag.ixB2mLeaf.personal)
              (chunkBlocksModel (full.drop (chunkIdx * 16384)) 0)
              0 (min (full.drop (chunkIdx * 16384)).length 16384) =
          b2m16NodeTree ⟨full.toArray⟩ (chunkIdx * 2 ^ 0) (2 ^ 0) false := by
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [compressBlocksModel_eq_hashLeaf, hchunkEq, b2m16NodeTree_one]; rfl
      rw [hcvEq] at evms
      obtain ⟨extM, st', hmod', hst'⟩ :=
        merge_stack_refines ⟨full.toArray⟩ st (by omega) (by omega) hmod
          (hst.mono (extT.trans (Heap.Extends.snoc _ _))) (repDigest64_snoc _ _) evms
      obtain ⟨rfl, rfl⟩ := u64_wrappingSucc_k evws
      have hsucc : chunkIdx.toUInt64 + 1 = (chunkIdx + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hidx64, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        simp only [UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hsucc] at evrec
      have hdropNext : (full.drop (chunkIdx * 16384)).drop (128 * 128) =
          full.drop ((chunkIdx + 1) * 16384) := by
        rw [List.drop_drop, show chunkIdx * 16384 + 128 * 128 = (chunkIdx + 1) * 16384 by omega]
      rw [hdropNext] at hsrest hremMore
      have hlenDrop : (full.drop ((chunkIdx + 1) * 16384)).length < bound := by
        have hpos := List.length_pos_of_ne_nil hremMore
        simp at hbd hpos ⊢; omega
      cases bound with
      | zero => omega
      | succ bound' =>
        obtain ⟨extR, hres⟩ :=
          hash_chunks_refines_aux full hfull bound' (chunkIdx + 1) st'
            (by omega) (.inr hremMore)
            (by have hpos := List.length_pos_of_ne_nil hremMore; simp at hpos; omega)
            hmod' hst' (stream_mono ((Heap.Extends.snoc _ _).trans extM) hsrest) evrec
        exact ⟨extT.trans ((Heap.Extends.snoc _ _).trans (extM.trans extR)), hres⟩

/-- **`B2M16::hash`** refines `b2m16Digest` (`Cryptix.B2M16.root`) for all byte streams `< 2^56`. -/
theorem hash_b2m16_refines {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hl : l.length < 2 ^ 56) (hs : Stream h l inp)
    (ev : ObsFn W "B2M16::hash" [inp] h r h' cs) :
    Heap.Extends h h' ∧ r = digest64V (b2m16Digest l) := by
  obtain ⟨_, _, hm, evhc, -⟩ := «B2M16::hash».obs ev
  subst hm
  have hzero : (.tuple [.field 0, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] : SourceValue F) = u64W (0 : Nat).toUInt64 :=
    u64W_zero_tuple
  rw [hzero] at evhc
  have hst0 : RepCvStack (h ++ [.construct "B2M16::CvStackNode" "Nil" []]) []
      (.ptr (.enum "B2M16::CvStackNode") h.length) :=
    .nil List.getElem?_concat_length
  have hmod0 : CvStackModel ⟨l.toArray⟩ 0 0 [] := by rw [CvStackModel.eq_def]; simp
  obtain ⟨ext, hr⟩ := hash_chunks_refines_aux l hl l.length 0 []
    (by simp) (.inl rfl) (by omega) hmod0 hst0
    (by simpa using stream_mono (Heap.Extends.snoc _ _) hs) evhc
  exact ⟨(Heap.Extends.snoc _ _).trans ext, hr⟩

/-- **`B2M16::hash` + `B2M16::pack_digest`** refines `wordsV (b2m16KeyDigest l)`. -/
theorem pack_hash_b2m16_spec {l : List UInt8} {inp dh v : SourceValue F}
    {h mh h' : Heap F} {cs1 cs2 : List (Call F)} (hl : l.length < 2 ^ 56) (hs : Stream h l inp)
    (evh : ObsFn W "B2M16::hash" [inp] h dh mh cs1)
    (evp : ObsFn W "B2M16::pack_digest" [dh] mh v h' cs2) :
    Heap.Extends h h' ∧ v = wordsV (b2m16KeyDigest l) := by
  obtain ⟨ext1, rfl⟩ := hash_b2m16_refines hl hs evh
  obtain ⟨rfl, rfl⟩ := pack_digest_refines evp
  exact ⟨ext1, rfl⟩

/-- **`B2M16::bytes_to_addr`** refines `RepAddr64 h' (b2m16Addr l)`. -/
theorem bytes_to_addr_b2m16_refines {l : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hl : l.length < 2 ^ 56) (hs : Stream h l inp)
    (ev : ObsFn W "B2M16::bytes_to_addr" [inp] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (b2m16Addr l) r := by
  obtain ⟨_, _, _, _, evh, evd, -⟩ := «B2M16::bytes_to_addr».obs ev
  obtain ⟨ext1, rfl⟩ := hash_b2m16_refines hl hs evh
  obtain ⟨ext2, hrep⟩ := digest64_to_addr_refines evd
  exact ⟨ext1.trans ext2, hrep⟩

/-! ## 64-byte `Aggregation` stream & parser refinements -/

/-- **`UInt8::to_field`** is the identity; no allocation. -/
theorem to_field_refines64 {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h ∧ cs = [] := by
  obtain ⟨rfl, rfl, rfl⟩ := «UInt8::to_field».obs ob
  exact ⟨rfl, rfl, rfl⟩

/-- **`Aggregation::aggr_read_byte`** reads one byte from a `Stream`. -/
theorem read_byte_refines64 {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_byte" [s] h r h' cs) :
    h' = h ∧ cs = [] ∧ ∃ (b : UInt8) (l' : List UInt8) (rest : SourceValue F),
      l = b :: l' ∧ r = .tuple [byteV b, rest] ∧ Stream h l' rest := by
  obtain ⟨xb, xr, ld, rfl, rfl, rfl⟩ := «Aggregation::aggr_read_byte».obs ob
  obtain ⟨b, l', rfl, rfl, hl'⟩ := stream_cons_inv hs ld
  exact ⟨rfl, rfl, b, l', xr, rfl, rfl, hl'⟩

/-- **`Aggregation::aggr_read_32`** reads 32 bytes from a `Stream` without allocating. -/
theorem read_32_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_32" [s] h r h' cs) :
    h' = h ∧ 32 ≤ l.length ∧ ∃ rest,
      r = .tuple [.tuple ((l.take 32).map bv), rest] ∧ Stream h (l.drop 32) rest := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
    l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, rfl, rfl, -⟩ :=
    «Aggregation::aggr_read_32».obs ob
  obtain ⟨b0, t0, rfl, rfl, q0⟩ := stream_cons_inv hs l0
  obtain ⟨b1, t1, rfl, rfl, q1⟩ := stream_cons_inv q0 l1
  obtain ⟨b2, t2, rfl, rfl, q2⟩ := stream_cons_inv q1 l2
  obtain ⟨b3, t3, rfl, rfl, q3⟩ := stream_cons_inv q2 l3
  obtain ⟨b4, t4, rfl, rfl, q4⟩ := stream_cons_inv q3 l4
  obtain ⟨b5, t5, rfl, rfl, q5⟩ := stream_cons_inv q4 l5
  obtain ⟨b6, t6, rfl, rfl, q6⟩ := stream_cons_inv q5 l6
  obtain ⟨b7, t7, rfl, rfl, q7⟩ := stream_cons_inv q6 l7
  obtain ⟨b8, t8, rfl, rfl, q8⟩ := stream_cons_inv q7 l8
  obtain ⟨b9, t9, rfl, rfl, q9⟩ := stream_cons_inv q8 l9
  obtain ⟨b10, t10, rfl, rfl, q10⟩ := stream_cons_inv q9 l10
  obtain ⟨b11, t11, rfl, rfl, q11⟩ := stream_cons_inv q10 l11
  obtain ⟨b12, t12, rfl, rfl, q12⟩ := stream_cons_inv q11 l12
  obtain ⟨b13, t13, rfl, rfl, q13⟩ := stream_cons_inv q12 l13
  obtain ⟨b14, t14, rfl, rfl, q14⟩ := stream_cons_inv q13 l14
  obtain ⟨b15, t15, rfl, rfl, q15⟩ := stream_cons_inv q14 l15
  obtain ⟨b16, t16, rfl, rfl, q16⟩ := stream_cons_inv q15 l16
  obtain ⟨b17, t17, rfl, rfl, q17⟩ := stream_cons_inv q16 l17
  obtain ⟨b18, t18, rfl, rfl, q18⟩ := stream_cons_inv q17 l18
  obtain ⟨b19, t19, rfl, rfl, q19⟩ := stream_cons_inv q18 l19
  obtain ⟨b20, t20, rfl, rfl, q20⟩ := stream_cons_inv q19 l20
  obtain ⟨b21, t21, rfl, rfl, q21⟩ := stream_cons_inv q20 l21
  obtain ⟨b22, t22, rfl, rfl, q22⟩ := stream_cons_inv q21 l22
  obtain ⟨b23, t23, rfl, rfl, q23⟩ := stream_cons_inv q22 l23
  obtain ⟨b24, t24, rfl, rfl, q24⟩ := stream_cons_inv q23 l24
  obtain ⟨b25, t25, rfl, rfl, q25⟩ := stream_cons_inv q24 l25
  obtain ⟨b26, t26, rfl, rfl, q26⟩ := stream_cons_inv q25 l26
  obtain ⟨b27, t27, rfl, rfl, q27⟩ := stream_cons_inv q26 l27
  obtain ⟨b28, t28, rfl, rfl, q28⟩ := stream_cons_inv q27 l28
  obtain ⟨b29, t29, rfl, rfl, q29⟩ := stream_cons_inv q28 l29
  obtain ⟨b30, t30, rfl, rfl, q30⟩ := stream_cons_inv q29 l30
  obtain ⟨b31, t31, rfl, rfl, q31⟩ := stream_cons_inv q30 l31
  exact ⟨rfl, by simp, _, rfl, by simpa using q31⟩

private theorem repAddr64_snoc (h : Heap F) (a : Addr64) (v : SourceValue F) (ty : Aiur.Ty)
    (hty : ty = addr64Ty) (hv : v = addr64V a) :
    RepAddr64 (h ++ [v]) a (.ptr ty h.length) :=
  ⟨h.length, by rw [hty], by rw [List.getElem?_concat_length, hv]⟩

/-- **`Aggregation::aggr_read_address`** reads 64 bytes and allocates a `B2M16::Address64Ref`. -/
theorem read_address64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ 64 ≤ l.length ∧ ∃ av rest,
      r = .tuple [av, rest] ∧
      RepAddr64 h' (addr64OfList (l.take 64)) av ∧
      Stream h' (l.drop 64) rest := by
  obtain ⟨_, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e1, e2, rfl, hm,
    p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
    p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, rfl, -⟩ :=
    «Aggregation::aggr_read_address».obs ob
  obtain ⟨rfl, h32a, s1, h1, hs1⟩ := read_32_refines hs e1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1
  rcases h1 with ⟨rfl, rfl⟩
  obtain ⟨rfl, h32b, s2, h2, hs2⟩ := read_32_refines hs1 e2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  rcases h2 with ⟨rfl, rfl⟩
  rw [List.drop_drop] at hs2
  have h64 : 64 ≤ l.length := by simp at h32b; omega
  have hpr : ∀ (xs : List UInt8) (i : Nat) (hi : i < xs.length) (hi32 : i < 32),
      projectValue (.tuple ((xs.take 32).map bv)) i = .ok (bv xs[i]) := by
    intro xs i hi hi32
    simp [projectValue, List.getElem?_map, hi32,
      List.getElem?_eq_getElem hi, pure, Except.pure]
  have hprL : ∀ (i : Nat) (hi : i < 32),
      projectValue (.tuple ((l.take 32).map bv)) i = .ok (bv l[i]) :=
    fun i hi => hpr l i (by omega) hi
  have hprH : ∀ (i : Nat) (hi : i < 32),
      projectValue (.tuple (((l.drop 32).take 32).map bv)) i = .ok (bv l[32 + i]) := by
    intro i hi
    have := hpr (l.drop 32) i (by simp; omega) hi
    simpa [List.getElem_drop] using this
  obtain rfl := ok_inj ((hprL 0 (by omega)).symm.trans p0)
  obtain rfl := ok_inj ((hprL 1 (by omega)).symm.trans p1)
  obtain rfl := ok_inj ((hprL 2 (by omega)).symm.trans p2)
  obtain rfl := ok_inj ((hprL 3 (by omega)).symm.trans p3)
  obtain rfl := ok_inj ((hprL 4 (by omega)).symm.trans p4)
  obtain rfl := ok_inj ((hprL 5 (by omega)).symm.trans p5)
  obtain rfl := ok_inj ((hprL 6 (by omega)).symm.trans p6)
  obtain rfl := ok_inj ((hprL 7 (by omega)).symm.trans p7)
  obtain rfl := ok_inj ((hprL 8 (by omega)).symm.trans p8)
  obtain rfl := ok_inj ((hprL 9 (by omega)).symm.trans p9)
  obtain rfl := ok_inj ((hprL 10 (by omega)).symm.trans p10)
  obtain rfl := ok_inj ((hprL 11 (by omega)).symm.trans p11)
  obtain rfl := ok_inj ((hprL 12 (by omega)).symm.trans p12)
  obtain rfl := ok_inj ((hprL 13 (by omega)).symm.trans p13)
  obtain rfl := ok_inj ((hprL 14 (by omega)).symm.trans p14)
  obtain rfl := ok_inj ((hprL 15 (by omega)).symm.trans p15)
  obtain rfl := ok_inj ((hprL 16 (by omega)).symm.trans p16)
  obtain rfl := ok_inj ((hprL 17 (by omega)).symm.trans p17)
  obtain rfl := ok_inj ((hprL 18 (by omega)).symm.trans p18)
  obtain rfl := ok_inj ((hprL 19 (by omega)).symm.trans p19)
  obtain rfl := ok_inj ((hprL 20 (by omega)).symm.trans p20)
  obtain rfl := ok_inj ((hprL 21 (by omega)).symm.trans p21)
  obtain rfl := ok_inj ((hprL 22 (by omega)).symm.trans p22)
  obtain rfl := ok_inj ((hprL 23 (by omega)).symm.trans p23)
  obtain rfl := ok_inj ((hprL 24 (by omega)).symm.trans p24)
  obtain rfl := ok_inj ((hprL 25 (by omega)).symm.trans p25)
  obtain rfl := ok_inj ((hprL 26 (by omega)).symm.trans p26)
  obtain rfl := ok_inj ((hprL 27 (by omega)).symm.trans p27)
  obtain rfl := ok_inj ((hprL 28 (by omega)).symm.trans p28)
  obtain rfl := ok_inj ((hprL 29 (by omega)).symm.trans p29)
  obtain rfl := ok_inj ((hprL 30 (by omega)).symm.trans p30)
  obtain rfl := ok_inj ((hprL 31 (by omega)).symm.trans p31)
  obtain rfl := ok_inj ((hprH 0 (by omega)).symm.trans q0)
  obtain rfl := ok_inj ((hprH 1 (by omega)).symm.trans q1)
  obtain rfl := ok_inj ((hprH 2 (by omega)).symm.trans q2)
  obtain rfl := ok_inj ((hprH 3 (by omega)).symm.trans q3)
  obtain rfl := ok_inj ((hprH 4 (by omega)).symm.trans q4)
  obtain rfl := ok_inj ((hprH 5 (by omega)).symm.trans q5)
  obtain rfl := ok_inj ((hprH 6 (by omega)).symm.trans q6)
  obtain rfl := ok_inj ((hprH 7 (by omega)).symm.trans q7)
  obtain rfl := ok_inj ((hprH 8 (by omega)).symm.trans q8)
  obtain rfl := ok_inj ((hprH 9 (by omega)).symm.trans q9)
  obtain rfl := ok_inj ((hprH 10 (by omega)).symm.trans q10)
  obtain rfl := ok_inj ((hprH 11 (by omega)).symm.trans q11)
  obtain rfl := ok_inj ((hprH 12 (by omega)).symm.trans q12)
  obtain rfl := ok_inj ((hprH 13 (by omega)).symm.trans q13)
  obtain rfl := ok_inj ((hprH 14 (by omega)).symm.trans q14)
  obtain rfl := ok_inj ((hprH 15 (by omega)).symm.trans q15)
  obtain rfl := ok_inj ((hprH 16 (by omega)).symm.trans q16)
  obtain rfl := ok_inj ((hprH 17 (by omega)).symm.trans q17)
  obtain rfl := ok_inj ((hprH 18 (by omega)).symm.trans q18)
  obtain rfl := ok_inj ((hprH 19 (by omega)).symm.trans q19)
  obtain rfl := ok_inj ((hprH 20 (by omega)).symm.trans q20)
  obtain rfl := ok_inj ((hprH 21 (by omega)).symm.trans q21)
  obtain rfl := ok_inj ((hprH 22 (by omega)).symm.trans q22)
  obtain rfl := ok_inj ((hprH 23 (by omega)).symm.trans q23)
  obtain rfl := ok_inj ((hprH 24 (by omega)).symm.trans q24)
  obtain rfl := ok_inj ((hprH 25 (by omega)).symm.trans q25)
  obtain rfl := ok_inj ((hprH 26 (by omega)).symm.trans q26)
  obtain rfl := ok_inj ((hprH 27 (by omega)).symm.trans q27)
  obtain rfl := ok_inj ((hprH 28 (by omega)).symm.trans q28)
  obtain rfl := ok_inj ((hprH 29 (by omega)).symm.trans q29)
  obtain rfl := ok_inj ((hprH 30 (by omega)).symm.trans q30)
  obtain rfl := ok_inj ((hprH 31 (by omega)).symm.trans q31)
  subst hm
  have hval :
      (.tuple [bv l[0], bv l[1], bv l[2], bv l[3], bv l[4], bv l[5], bv l[6], bv l[7],
               bv l[8], bv l[9], bv l[10], bv l[11], bv l[12], bv l[13], bv l[14], bv l[15],
               bv l[16], bv l[17], bv l[18], bv l[19], bv l[20], bv l[21], bv l[22], bv l[23],
               bv l[24], bv l[25], bv l[26], bv l[27], bv l[28], bv l[29], bv l[30], bv l[31],
               bv l[32], bv l[33], bv l[34], bv l[35], bv l[36], bv l[37], bv l[38], bv l[39],
               bv l[40], bv l[41], bv l[42], bv l[43], bv l[44], bv l[45], bv l[46], bv l[47],
               bv l[48], bv l[49], bv l[50], bv l[51], bv l[52], bv l[53], bv l[54], bv l[55],
               bv l[56], bv l[57], bv l[58], bv l[59], bv l[60], bv l[61], bv l[62], bv l[63]] : SourceValue F) =
      addr64V (addr64OfList (l.take 64)) := by
    simp only [addr64V, Value.tuple.injEq]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi64 : i < 64 := by simp at hi2; exact hi2
      simp only [List.getElem_map, Vector.getElem_toList, addr64OfList, Vector.getElem_ofFn,
        List.getD, List.getElem?_take, hi64, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : i < l.length), Option.getD_some]
      interval_cases i <;> rfl
  exact ⟨Heap.Extends.snoc _ _, h64, _, _, rfl,
    repAddr64_snoc _ _ _ _ (by simp only [bv, Value.type, addr64Ty, List.replicate]) hval,
    stream_mono (Heap.Extends.snoc _ _) hs2⟩

theorem optAddr64Enum_eq :
    Names.«Options::Option<&[Field; 64]>» = optAddr64Enum := by decide +kernel

/-- **`Aggregation::aggr_get_opt_address`** reads an optional 64-byte address (`readOptAddr64`). -/
theorem get_opt_address64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_get_opt_address" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ oa l' optV restV,
      readOptAddr64 (ofBytes l) = some (oa, ofBytes l') ∧
      r = .tuple [optV, restV] ∧ RepOptAddr64 h' oa optV ∧ Stream h' l' restV := by
  rcases «Aggregation::aggr_get_opt_address».obs ob with
    ⟨_, _, _, _, _, _, erb, etf, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, erb, etf, era, rfl, rfl, -⟩
  · obtain ⟨rfl, _, b, l', rest, rfl, hrb, hsl'⟩ := read_byte_refines64 hs erb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
    rcases hrb with ⟨rfl, rfl⟩
    obtain ⟨htf, rfl, _⟩ := to_field_refines64 etf
    have hb0 : b.toNat = 0 := natCast_inj_f (by have := b.toNat_lt; omega) (by decide)
      (Value.field.inj htf.symm)
    refine ⟨Heap.Extends.refl _, none, l', _, _, ?_, rfl, ?_, hsl'⟩
    · simp [readOptAddr64, ofBytes, readU8, hb0]
    · simp [RepOptAddr64, optAddr64Enum_eq]
  · obtain ⟨rfl, _, b, l', rest, rfl, hrb, hsl'⟩ := read_byte_refines64 hs erb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
    rcases hrb with ⟨rfl, rfl⟩
    obtain ⟨htf, rfl, _⟩ := to_field_refines64 etf
    have hb1 : b.toNat = 1 := natCast_inj_f (by have := b.toNat_lt; omega) (by decide)
      (Value.field.inj htf.symm)
    obtain ⟨ext, h64, av, stopV, hra, hrepA, hsStop⟩ := read_address64_refines hsl' era
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hra
    rcases hra with ⟨rfl, rfl⟩
    refine ⟨ext, some (addr64OfList (l'.take 64)), l'.drop 64, _, _, ?_, rfl, ?_, hsStop⟩
    · simp [readOptAddr64, ofBytes, readU8, hb1, readAddr64_ofBytes l' h64]
    · exact ⟨_, by rw [optAddr64Enum_eq], hrepA⟩

/-- **`Aggregation::aggr_opt_address_eq`** compares optional 64-byte addresses. -/
theorem opt_address64_eq_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {o p : Option Addr64} (hx : RepOptAddr64 h o x) (hy : RepOptAddr64 h p y)
    (ob : ObsFn W "Aggregation::aggr_opt_address_eq" [x, y] h r h' cs) :
    r = .field (if o = p then 1 else 0) ∧ h' = h := by
  rcases «Aggregation::aggr_opt_address_eq».obs ob with
    ⟨ex, ey, rfl, rfl, -⟩ | ⟨w, ex, -, ey, rfl, rfl, -⟩ | ⟨w, -, ex, ey, rfl, rfl, -⟩ |
    ⟨vx, vy, cs', -, ex, -, ey, ev, -⟩
  · subst ex ey
    cases o with
    | none =>
      cases p with
      | none => exact ⟨by simp, rfl⟩
      | some _ => obtain ⟨_, he, _⟩ := hy; simp at he
    | some _ => obtain ⟨_, he, _⟩ := hx; simp at he
  · subst ex ey
    cases o with
    | none =>
      cases p with
      | none => simp [RepOptAddr64] at hy
      | some _ => exact ⟨by simp, rfl⟩
    | some _ => obtain ⟨_, he, _⟩ := hx; simp at he
  · subst ex ey
    cases o with
    | none => simp [RepOptAddr64] at hx
    | some _ =>
      cases p with
      | none => exact ⟨by simp, rfl⟩
      | some _ => obtain ⟨_, he, _⟩ := hy; simp at he
  · subst ex ey
    cases o with
    | none => simp [RepOptAddr64] at hx
    | some d =>
      cases p with
      | none => simp [RepOptAddr64] at hy
      | some e =>
        obtain ⟨px, hex, hpx⟩ := hx
        obtain ⟨py, hey, hpy⟩ := hy
        rw [← optAddr64Enum_eq] at hex hey
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hex hey
        subst hex hey
        obtain ⟨hr, hh⟩ := address64_eq_refines hpx hpy ev
        exact ⟨by simpa [Option.some.injEq] using hr, hh⟩

/-- **`Aggregation::aggr_assert_same_context_base`** checks 64-byte `(spec, binding, validator)`. -/
theorem assert_same_context_base64_refines {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {c d : CheckEnvCtx64} (hx : RepCtx64 h c x) (hy : RepCtx64 h d y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_context_base" [x, y] h r h' cs) :
    assertSameContextBase64 c d = 1 ∧ h' = h := by
  obtain ⟨sa, ba, oa, va, sb, bb, ob', vb, v1, m1, cs1, v2, m2, cs2, ex, ey, ev1, e1, ev2, e2, ev,
    -, rfl, -⟩ := «Aggregation::aggr_assert_same_context_base».obs ob
  obtain ⟨s, b, o, rfl, hs, hb, -, hcv⟩ := hx
  obtain ⟨s', b', o', rfl, hs', hb', -, hdv⟩ := hy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ex ey
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ex
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ey
  obtain ⟨r1, rfl⟩ := address64_eq_refines hs hs' ev1
  obtain ⟨r2, rfl⟩ := address64_eq_refines hb hb' ev2
  subst r1 r2
  have q1 : c.spec = d.spec := by
    by_contra hne; simp [hne] at e1
  have q2 : c.binding = d.binding := by
    by_contra hne; simp [hne] at e2
  have q3 : c.validator = d.validator :=
    natCast_inj_f hcv hdv (Value.field.inj ev)
  exact ⟨by simp [assertSameContextBase64, q1, q2, q3], rfl⟩

/-- **`Aggregation::aggr_parse_check_env`** refines `parseCheckEnv64`. -/
theorem parse_check_env64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check_env" [s] h r h' cs) :
    Heap.Extends h h' ∧
    let out := parseCheckEnv64 (ofBytes l)
    out.ok = 1 ∧ ∃ cv rv av,
      r = .tuple [cv, rv, av] ∧
      RepCtx64 h' out.ctx cv ∧ RepAddr64 h' out.root rv ∧ RepOptAddr64 h' out.assumptions av := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    erb1, etf1, h229, erb2, etf2, h4, erb3, etf3, os3, os4, om1, os5, om2, hzero,
    eraS, eraB, eoaA, eraR, eoaM, ldNil, rfl, rfl, -⟩ :=
    «Aggregation::aggr_parse_check_env».obs ob
  obtain ⟨rfl, _, b1, l1, s1, rfl, h1, hs1⟩ := read_byte_refines64 hs erb1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1; rcases h1 with ⟨rfl, rfl⟩
  obtain ⟨htf1, rfl, _⟩ := to_field_refines64 etf1
  have hb1 : b1.toNat = 229 := natCast_inj_f (by have := b1.toNat_lt; omega) (by decide)
    (Value.field.inj (htf1.symm.trans h229))
  obtain ⟨rfl, _, b2, l2, s2, rfl, h2, hs2⟩ := read_byte_refines64 hs1 erb2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2; rcases h2 with ⟨rfl, rfl⟩
  obtain ⟨htf2, rfl, _⟩ := to_field_refines64 etf2
  have hb2 : b2.toNat = 4 := natCast_inj_f (by have := b2.toNat_lt; omega) (by decide)
    (Value.field.inj (htf2.symm.trans h4))
  obtain ⟨rfl, _, b3, l3, s3, rfl, h3, hs3⟩ := read_byte_refines64 hs2 erb3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3; rcases h3 with ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl, _⟩ := to_field_refines64 etf3
  obtain rfl := binop_sub os3
  obtain rfl := binop_sub os4
  obtain rfl := binop_mul om1
  obtain rfl := binop_sub os5
  obtain rfl := binop_mul om2
  have hprod : (((b3.toNat : F) - 3) * ((b3.toNat : F) - 4)) * ((b3.toNat : F) - 5) = 0 :=
    Value.field.inj hzero
  have hb3 : b3.toNat = 3 ∨ b3.toNat = 4 ∨ b3.toNat = 5 := by
    have hlt := b3.toNat_lt
    rcases mul_eq_zero.mp hprod with h34 | h5
    · rcases mul_eq_zero.mp h34 with h3' | h4'
      · exact .inl (natCast_inj_f (by omega) (by decide) (sub_eq_zero.mp h3'))
      · exact .inr (.inl (natCast_inj_f (by omega) (by decide) (sub_eq_zero.mp h4')))
    · exact .inr (.inr (natCast_inj_f (by omega) (by decide) (sub_eq_zero.mp h5)))
  obtain ⟨extS, h64S, specV, s4, hrS, hrepS, hs4⟩ := read_address64_refines hs3 eraS
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrS; rcases hrS with ⟨rfl, rfl⟩
  obtain ⟨extB, h64B, bindV, s5, hrB, hrepB, hs5⟩ := read_address64_refines hs4 eraB
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrB; rcases hrB with ⟨rfl, rfl⟩
  obtain ⟨extA, ax, l6, axV, s6, hreadA, hrA, hrepA, hs6⟩ := get_opt_address64_refines hs5 eoaA
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrA; rcases hrA with ⟨rfl, rfl⟩
  obtain ⟨extR, h64R, rootV, s7, hrR, hrepR, hs7⟩ := read_address64_refines hs6 eraR
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrR; rcases hrR with ⟨rfl, rfl⟩
  obtain ⟨extM, asm, l8, asmV, stopV, hreadM, hrM, hrepM, hsStop⟩ := get_opt_address64_refines hs7 eoaM
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrM; rcases hrM with ⟨rfl, rfl⟩
  obtain rfl := stream_nil_inv hsStop ldNil
  have hb1eq : b1 = 229 := UInt8.toNat_inj.mp hb1
  have hb2eq : b2 = 4 := UInt8.toNat_inj.mp hb2
  have hb3eq : b3 = 3 ∨ b3 = 4 ∨ b3 = 5 := by
    rcases hb3 with h | h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
    · exact .inr (.inr (UInt8.toNat_inj.mp h))
  subst hb1eq hb2eq
  have hout : parseCheckEnv64 (ofBytes (229 :: 4 :: b3 :: l3)) =
      ⟨1, ⟨addr64OfList (l3.take 64), addr64OfList ((l3.drop 64).take 64), ax, b3.toNat⟩,
        addr64OfList (l6.take 64), asm⟩ := by
    rcases hb3eq with rfl | rfl | rfl <;>
    · change (match readAddr64 (ofBytes l3) with
        | none => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none
        | some (spec, s4) => match readAddr64 s4 with
        | none => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none
        | some (binding, s5) => match readOptAddr64 s5 with
        | none => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none
        | some (ax', s6) => match readAddr64 s6 with
        | none => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none
        | some (root, s7) => match readOptAddr64 s7 with
        | none => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none
        | some (asm', .nil) => ParseCheckEnvOut64.mk 1 ⟨spec, binding, ax', _⟩ root asm'
        | some (_, .cons _ _) => ParseCheckEnvOut64.mk 0 zeroCtx64 zeroAddr64 none) = _
      simp only [readAddr64_ofBytes l3 h64S, readAddr64_ofBytes (l3.drop 64) h64B,
          hreadA, readAddr64_ofBytes l6 h64R, hreadM]
      rfl
  refine ⟨extS.trans (extB.trans (extA.trans (extR.trans extM))), ?_⟩
  dsimp only
  rw [hout]
  refine ⟨rfl, _, _, _, rfl, ?_, hrepR.mono extM, hrepM⟩
  refine ⟨_, _, _, rfl,
    hrepS.mono (extB.trans (extA.trans (extR.trans extM))),
    hrepB.mono (extA.trans (extR.trans extM)),
    hrepA.mono (extR.trans extM), ?_⟩
  dsimp only; unfold Canon; rcases hb3eq with rfl | rfl | rfl <;> decide

/-- info: 'Refine.Aggr.B2M16.hash_b2m16_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hash_b2m16_refines

/-- info: 'Refine.Aggr.B2M16.bytes_to_addr_b2m16_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytes_to_addr_b2m16_refines

/-- info: 'Refine.Aggr.B2M16.parse_check_env64_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parse_check_env64_refines

end Refine.Aggr.B2M16
