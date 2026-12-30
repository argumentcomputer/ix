import IxCCAiur.Compression.Refine.SysDes.Claims
import Ix.Cert.MultiStarkSource.Obs.MSystemDeserialize

/-! # The key's fixed-width and list readers (`Refine.SysDes.Leaves`)

The readers of `SystemDeserialize` below `read_sys_circuit`, each against its mirror in
`StarkWire` on the bytes `l` of the stream it reads (`Leaf.Stream`):

| deployed (`SystemDeserialize::…`) | mirror                         | lemma                    |
|-----------------------------------|--------------------------------|--------------------------|
| `read_vk_u8`, `read_vk_tag`        | `readU8`                       | `vk_u8_step`, `vk_tag_step` |
| `read_vk_u16`                      | `readU16LE`                    | `vk_u16_step`            |
| `read_vk_u16_limb`                 | `readU16Limb`                  | `vk_u16_limb_step`       |
| `read_vk_u32_limb`                 | `readU32Limb`                  | `vk_u32_limb_step`       |
| `read_vk_u64`                      | `readU64LE`                    | `vk_u64_step`            |
| `read_field`                       | `readGlCanonical`              | `read_field_step`        |
| `read_vk_digest`                   | `readDigest`                   | `vk_digest_step`         |
| `read_vk_cap_n`                    | `readVkCapN`                   | `read_vk_cap_n_obs`      |
| `read_node_ids_n`                  | `readNodeIdsN`                 | `read_node_ids_n_obs`    |
| `read_sys_lookup`                  | `readSysLookup`                | `read_sys_lookup_step`   |
| `read_sys_lookups_n`               | `readSysLookupsN`              | `read_sys_lookups_n_obs` |
| `lookup_groups_count`              | `lookupGroupsCount`            | `lookup_groups_count_obs`|
| `byte_popcount`                    | `bytePopcount`                 | `byte_popcount_obs`      |
| `read_opt_commit`                  | `readOptCommit`                | `read_opt_commit_step`   |
| `read_opt_idx_n`                   | `readOptIdxN`                  | `read_opt_idx_n_obs`     |
| `trailer_ranked`                   | `trailerShapeOk`, `rankedCount`| `trailer_ranked_obs`     |

Each states: the derivation consumes a prefix of `l`, the mirror on `ofBytes l` succeeds with
the value the derivation returns (under the representation relations of `Refine.Rep.Sys`), and
the rest stream holds the bytes the mirror leaves. The counted readers are inducted on the
count, a canonical natural; a count is a `u16` of the key, so no execution bound is needed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)

/-! ## Values -/

/-- The value of two little-endian bytes. -/
def u16 (b0 b1 : UInt8) : Nat := b0.toNat + 256 * b1.toNat

theorem u16_lt (b0 b1 : UInt8) : u16 b0 b1 < 65536 := by
  have := b0.toNat_lt; have := b1.toNat_lt; unfold u16; omega

theorem canon_of_lt65536 {n : Nat} (h : n < 65536) : Canon n := canon_of_lt32 (by omega)

theorem u16_field (b0 b1 : UInt8) :
    (.field ((b0.toNat : F) + 256 * (b1.toNat : F)) : SourceValue F) = natV (u16 b0 b1) := by
  simp only [natV, u16]
  congr 1
  push_cast
  ring

theorem le4_field (b0 b1 b2 b3 : UInt8) :
    (.field ((b0.toNat : F) + 256 * (b1.toNat : F) + 65536 * (b2.toNat : F) +
      16777216 * (b3.toNat : F)) : SourceValue F) = natV (le4 b0 b1 b2 b3) := by
  simp only [natV, le4]
  congr 1
  push_cast
  ring

/-- The transcript limb of a `u16`. -/
def limb16 (b0 b1 : UInt8) : U64Bytes :=
  { b0 := b0.toNat, b1 := b1.toNat, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }

/-- The transcript limb of a `u32`. -/
def limb32 (b0 b1 b2 b3 : UInt8) : U64Bytes :=
  { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat, b4 := 0, b5 := 0, b6 := 0,
    b7 := 0 }

theorem u64V_limb16 (b0 b1 : UInt8) :
    u64V (limb16 b0 b1) = (.tuple [byteV b0, byteV b1, .field 0, .field 0, .field 0, .field 0,
      .field 0, .field 0] : SourceValue F) := by
  simp [u64V, limb16, natV, byteV]

theorem u64V_limb32 (b0 b1 b2 b3 : UInt8) :
    u64V (limb32 b0 b1 b2 b3) = (.tuple [byteV b0, byteV b1, byteV b2, byteV b3, .field 0,
      .field 0, .field 0, .field 0] : SourceValue F) := by
  simp [u64V, limb32, natV, byteV]

theorem u64Ok_limb16 (b0 b1 : UInt8) : U64Ok (limb16 b0 b1) := by
  simp only [U64Ok, limb16]
  exact ⟨b0.toNat_lt, b1.toNat_lt, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem u64Ok_limb32 (b0 b1 b2 b3 : UInt8) : U64Ok (limb32 b0 b1 b2 b3) := by
  simp only [U64Ok, limb32]
  exact ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, by omega, by omega, by omega,
    by omega⟩

theorem readU16LE_bytes (b0 b1 : UInt8) (l : List UInt8) :
    readU16LE (ofBytes (b0 :: b1 :: l)) = { ok := 1, val := u16 b0 b1, rest := ofBytes l } :=
  readU16LE_cons b0 b1 l

theorem readU16Limb_bytes (b0 b1 : UInt8) (l : List UInt8) :
    readU16Limb (ofBytes (b0 :: b1 :: l)) =
      { ok := 1, val := u16 b0 b1, limb := limb16 b0 b1, rest := ofBytes l } :=
  readU16Limb_cons b0 b1 l

theorem readU32Limb_bytes (b0 b1 b2 b3 : UInt8) (l : List UInt8) :
    readU32Limb (ofBytes (b0 :: b1 :: b2 :: b3 :: l)) =
      { ok := 1, val := le4 b0 b1 b2 b3, limb := limb32 b0 b1 b2 b3, rest := ofBytes l } :=
  readU32Limb_cons b0 b1 b2 b3 l

/-! ## Bytes, tags and fixed-width integers -/

theorem vk_u8_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F} {cs : List (Call F)}
    (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_u8" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b l', l = b :: l' ∧ x = byteV b ∧ Stream h l' s' := by
  obtain ⟨x0, q, hl, hr, hh, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_u8».obs ev
  obtain ⟨b, l', rfl, rfl, hq⟩ := stream_load hs hl
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hh, b, l', rfl, rfl, hq⟩

theorem vk_tag_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F} {cs : List (Call F)}
    (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_tag" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b l', l = b :: l' ∧ x = byteV b ∧ Stream h l' s' := by
  obtain ⟨m1, _, xb, xrest, v, m2, _, h1, h2, h3, h4, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_tag».obs ev
  obtain ⟨rfl, b, l', rfl, rfl, hq⟩ := vk_u8_step hs h1
  obtain ⟨rfl, rfl⟩ := toField_obs h3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨h4, b, l', rfl, rfl, hq⟩

theorem vk_u16_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F} {cs : List (Call F)}
    (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_u16" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b0 b1 l', l = b0 :: b1 :: l' ∧ x = natV (u16 b0 b1) ∧ Stream h l' s' := by
  obtain ⟨m0, _, xb0, xs0, m1, _, xb1, xs1, v, m4, x1, y1, m3, _, y2, _, h1, h2, h3, h4, h5, h6,
    h7, h8, _⟩ := MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_u16».obs ev
  obtain ⟨rfl, b0, l0, rfl, rfl, q0⟩ := vk_u8_step hs h1
  obtain ⟨rfl, b1, l1, rfl, rfl, q1⟩ := vk_u8_step q0 h2
  obtain ⟨rfl, rfl⟩ := toField_obs h4
  obtain ⟨rfl, rfl⟩ := toField_obs h5
  rw [mul_field] at h6
  cases h6
  rw [add_field] at h7
  cases h7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  obtain ⟨rfl, rfl⟩ := h3
  exact ⟨h8, b0, b1, l1, rfl, u16_field b0 b1, q1⟩

theorem vk_u16_limb_step {l : List UInt8} {s x lv s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_u16_limb" [s] h (.tuple [x, lv, s']) m cs) :
    m = h ∧ ∃ b0 b1 l', l = b0 :: b1 :: l' ∧ x = natV (u16 b0 b1) ∧
      lv = u64V (limb16 b0 b1) ∧ Stream h l' s' := by
  obtain ⟨m0, _, xb0, xs0, m1, _, xb1, xs1, v, m4, x1, y1, m3, _, y2, _, h1, h2, h3, h4, h5, h6,
    h7, h8, _⟩ := MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_u16_limb».obs ev
  obtain ⟨rfl, b0, l0, rfl, rfl, q0⟩ := vk_u8_step hs h1
  obtain ⟨rfl, b1, l1, rfl, rfl, q1⟩ := vk_u8_step q0 h2
  obtain ⟨rfl, rfl⟩ := toField_obs h4
  obtain ⟨rfl, rfl⟩ := toField_obs h5
  rw [mul_field] at h6
  cases h6
  rw [add_field] at h7
  cases h7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  exact ⟨h8, b0, b1, l1, rfl, u16_field b0 b1, (u64V_limb16 b0 b1).symm, q1⟩

theorem vk_u32_limb_step {l : List UInt8} {s x lv s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_u32_limb" [s] h (.tuple [x, lv, s']) m cs) :
    m = h ∧ ∃ b0 b1 b2 b3 l', l = b0 :: b1 :: b2 :: b3 :: l' ∧ x = natV (le4 b0 b1 b2 b3) ∧
      lv = u64V (limb32 b0 b1 b2 b3) ∧ Stream h l' s' := by
  obtain ⟨m0, _, xb0, xs0, m1, _, xb1, xs1, m2, _, xb2, xs2, m3, _, xb3, xs3, v, mE, xA, yA, mC,
    xB, yB, mB, xC, yC, mA, _, yD, _, yE, _, yF, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_u32_limb».obs ev
  obtain ⟨rfl, b0, l0, rfl, rfl, q0⟩ := vk_u8_step hs h1
  obtain ⟨rfl, b1, l1, rfl, rfl, q1⟩ := vk_u8_step q0 h2
  obtain ⟨rfl, b2, l2, rfl, rfl, q2⟩ := vk_u8_step q1 h3
  obtain ⟨rfl, b3, l3, rfl, rfl, q3⟩ := vk_u8_step q2 h4
  obtain ⟨rfl, rfl⟩ := toField_obs h6
  obtain ⟨rfl, rfl⟩ := toField_obs h7
  rw [mul_field] at h8
  cases h8
  rw [add_field] at h9
  cases h9
  obtain ⟨rfl, rfl⟩ := toField_obs h10
  rw [mul_field] at h11
  cases h11
  rw [add_field] at h12
  cases h12
  obtain ⟨rfl, rfl⟩ := toField_obs h13
  rw [mul_field] at h14
  cases h14
  rw [add_field] at h15
  cases h15
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h5
  obtain ⟨rfl, rfl, rfl⟩ := h5
  exact ⟨h16, b0, b1, b2, b3, l3, rfl, le4_field b0 b1 b2 b3, (u64V_limb32 b0 b1 b2 b3).symm, q3⟩

/-- The value of the eight bytes of a word. -/
abbrev wordV (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : SourceValue F :=
  .tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7]

theorem vk_u64_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F} {cs : List (Call F)}
    (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_u64" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l',
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧
      x = wordV b0 b1 b2 b3 b4 b5 b6 b7 ∧ Stream h l' s' := by
  obtain ⟨m0, _, xb0, xs0, m1, _, xb1, xs1, m2, _, xb2, xs2, m3, _, xb3, xs3, m4, _, xb4, xs4, m5,
    _, xb5, xs5, m6, _, xb6, xs6, m7, _, xb7, xs7, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_u64».obs ev
  obtain ⟨rfl, b0, l0, rfl, rfl, q0⟩ := vk_u8_step hs h1
  obtain ⟨rfl, b1, l1, rfl, rfl, q1⟩ := vk_u8_step q0 h2
  obtain ⟨rfl, b2, l2, rfl, rfl, q2⟩ := vk_u8_step q1 h3
  obtain ⟨rfl, b3, l3, rfl, rfl, q3⟩ := vk_u8_step q2 h4
  obtain ⟨rfl, b4, l4, rfl, rfl, q4⟩ := vk_u8_step q3 h5
  obtain ⟨rfl, b5, l5, rfl, rfl, q5⟩ := vk_u8_step q4 h6
  obtain ⟨rfl, b6, l6, rfl, rfl, q6⟩ := vk_u8_step q5 h7
  obtain ⟨rfl, b7, l7, rfl, rfl, q7⟩ := vk_u8_step q6 h8
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h9
  obtain ⟨rfl, rfl⟩ := h9
  exact ⟨h10, b0, b1, b2, b3, b4, b5, b6, b7, l7, rfl, rfl, q7⟩

theorem wordOf_pair (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    wordOf b0 b1 b2 b3 b4 b5 b6 b7 = u64BytesOfPair (le4 b0 b1 b2 b3) (le4 b4 b5 b6 b7) := by
  simp only [u64BytesOfPair, u64BytesOfU32_le4, wordOf]

theorem le8_split (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    le8 b0 b1 b2 b3 b4 b5 b6 b7 = le4 b0 b1 b2 b3 + 2 ^ 32 * le4 b4 b5 b6 b7 := by
  simp only [le8, le4]; omega

/-- The mirror's canonical reader on eight bytes of a canonical word. -/
theorem readGlCanonical_bytes {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} (l : List UInt8)
    (hlt : le8 b0 b1 b2 b3 b4 b5 b6 b7 < Cryptix.CertiFRI.P3.Goldilocks.order) :
    readGlCanonical (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l)) =
      { ok := 1, val := le8 b0 b1 b2 b3 b4 b5 b6 b7, rest := ofBytes l } := by
  have hv : glValBytes (wordOf b0 b1 b2 b3 b4 b5 b6 b7) = le8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    rw [wordOf_pair, glValBytes_u64BytesOfPair (le4_lt _ _ _ _) (le4_lt _ _ _ _)
      (by rw [← le8_split]; exact hlt), le8_split]
  simp [readGlCanonical, readU64LE_cons, glLtPBytes_wordOf hlt, hv]

theorem read_field_step_big {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_field" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l',
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧
      65535 < le8 b0 b1 b2 b3 b4 b5 b6 b7 ∧
      le8 b0 b1 b2 b3 b4 b5 b6 b7 < Cryptix.CertiFRI.P3.Goldilocks.order ∧
      x = natV (le8 b0 b1 b2 b3 b4 b5 b6 b7) ∧ Stream h l' s' := by
  obtain ⟨m1, _, xu, xj, vlt, m2, _, v, m3, xa6, t7, m6, xa5, t6, m5, xa4, t5, m4, xa3, t4, m3b,
    t2, t3, m2b, _, u2, _, u3, _, u4, _, u5, _, u6, _, u7, viz, miz, _, vval, mval, _,
    h1, h2, h3, p2, e2, p3, e3, o23, p4, e4, o4, p5, e5, o5, p6, e6, o6, p7, e7, o7,
    eiz, hiz0, hret, eval, hm, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_field».obs ev
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', rfl, rfl, q⟩ := vk_u64_step hs h1
  obtain ⟨hlt, rfl⟩ := glLtP_one h2 h3
  obtain rfl := (Except.ok.inj p2).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e2
  obtain rfl := (Except.ok.inj p3).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e3
  rw [add_field] at o23; cases o23
  obtain rfl := (Except.ok.inj p4).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e4
  rw [add_field] at o4; cases o4
  obtain rfl := (Except.ok.inj p5).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e5
  rw [add_field] at o5; cases o5
  obtain rfl := (Except.ok.inj p6).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e6
  rw [add_field] at o6; cases o6
  obtain rfl := (Except.ok.inj p7).symm
  obtain ⟨rfl, rfl⟩ := toField_obs e7
  rw [add_field] at o7; cases o7
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.isZero_spec eiz.erase
  have hhiNe : b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat ≠ 0 := by
    intro h0
    have hb2 : b2.toNat = 0 := by omega
    have hb3 : b3.toNat = 0 := by omega
    have hb4 : b4.toNat = 0 := by omega
    have hb5 : b5.toNat = 0 := by omega
    have hb6 : b6.toNat = 0 := by omega
    have hb7 : b7.toNat = 0 := by omega
    simp [hb2, hb3, hb4, hb5, hb6, hb7] at hiz0
  have hbig : 65535 < le8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    have := b0.toNat_lt; have := b1.toNat_lt
    simp only [le8]; omega
  obtain ⟨rfl, rfl⟩ := glVal_bytes eval
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hret
  obtain ⟨rfl, rfl⟩ := hret
  exact ⟨hm, b0, b1, b2, b3, b4, b5, b6, b7, l', rfl, hbig, hlt, rfl, q⟩

theorem read_field_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_field" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l',
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧
      le8 b0 b1 b2 b3 b4 b5 b6 b7 < Cryptix.CertiFRI.P3.Goldilocks.order ∧
      x = natV (le8 b0 b1 b2 b3 b4 b5 b6 b7) ∧ Stream h l' s' := by
  obtain ⟨hm, b0, b1, b2, b3, b4, b5, b6, b7, l', hl, _, hlt, hx, q⟩ := read_field_step_big hs ev
  exact ⟨hm, b0, b1, b2, b3, b4, b5, b6, b7, l', hl, hlt, hx, q⟩

/-- The mirror digest of 32 bytes, as four words. -/
def digestOf (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
    e0 e1 e2 e3 e4 e5 e6 e7 : UInt8) : DigestBytes :=
  { d0 := wordOf b0 b1 b2 b3 b4 b5 b6 b7, d1 := wordOf c0 c1 c2 c3 c4 c5 c6 c7
    d2 := wordOf d0 d1 d2 d3 d4 d5 d6 d7, d3 := wordOf e0 e1 e2 e3 e4 e5 e6 e7 }

/-- **`read_vk_digest`** reads 32 bytes as a digest: the mirror's `readDigest`. -/
theorem vk_digest_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_vk_digest" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ d l', (readDigest (ofBytes l)) = { ok := 1, val := d, rest := ofBytes l' } ∧
      x = digestV d ∧ DigestOk d ∧ Stream h l' s' := by
  obtain ⟨m0, _, xa, j0, m1, _, xb, j1, m2, _, xc, j2, m3, _, xd, j3, h1, h2, h3, h4, h5, h6, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_digest».obs ev
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l0, rfl, rfl, q0⟩ := vk_u64_step hs h1
  obtain ⟨rfl, c0, c1, c2, c3, c4, c5, c6, c7, l1, rfl, rfl, q1⟩ := vk_u64_step q0 h2
  obtain ⟨rfl, d0, d1, d2, d3, d4, d5, d6, d7, l2, rfl, rfl, q2⟩ := vk_u64_step q1 h3
  obtain ⟨rfl, e0, e1, e2, e3, e4, e5, e6, e7, l3, rfl, rfl, q3⟩ := vk_u64_step q2 h4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h5
  obtain ⟨rfl, rfl⟩ := h5
  refine ⟨h6, digestOf b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
    e0 e1 e2 e3 e4 e5 e6 e7, l3, by rw [readDigest_cons]; rfl, rfl, ?_, q3⟩
  exact ⟨(repU64_wordOf [] _ _ _ _ _ _ _ _).2, (repU64_wordOf [] _ _ _ _ _ _ _ _).2,
    (repU64_wordOf [] _ _ _ _ _ _ _ _).2, (repU64_wordOf [] _ _ _ _ _ _ _ _).2⟩

/-! ## Counted readers -/

/-- **`read_vk_cap_n(s, c)`** reads `c` digests into a Merkle cap: the mirror's `readVkCapN`. -/
theorem read_vk_cap_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_vk_cap_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ ds l' cv q,
      readVkCapN (ofBytes l) c = { ok := 1, val := ds, rest := ofBytes l' } ∧
      r = .tuple [cv, q] ∧ RepMerkleCap h' ds cv ∧ Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_cap_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readVkCapN], h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepMerkleCap
      rw [digestPNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) h1
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_vk_cap_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xx, xj, m2, _, vsub, xrest, xj2, m4, m3, _, h2, h3, h4, h5, h6, h7, h8, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    · obtain ⟨rfl, d, l1, hd, rfl, hdok, q1⟩ := vk_digest_step hs h2
      obtain rfl := natV_sub_one h3
      obtain ⟨ext, ds, l', cv, q, hmir, hrr, hrep, hq⟩ := ih (Nat.lt_of_succ_lt hc) q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      have e1 : Heap.Extends m2 m3 := ⟨_, h7⟩
      have e2 : Heap.Extends m3 m4 := ⟨_, h6⟩
      subst h6 h7 h8 h5
      refine ⟨ext.trans (e1.trans e2), .cons d ds, l', _, _, ?_, rfl, ?_,
        stream_mono (e1.trans e2) hq⟩
      · simp [readVkCapN, hd, hmir]
      · have hp : RepDigestP (m2 ++ [digestV d]) d (.ptr (digestV d).type m2.length) :=
          ⟨m2.length, by rw [digestV_type], by simp, hdok⟩
        unfold RepMerkleCap at hrep ⊢
        rw [digestPNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repDigestP_mono hp (repList_heapMono₂ _ repDigestP_mono e1 hrep)

/-- **`read_node_ids_n(s, c)`** reads `c` node ids: the mirror's `readNodeIdsN`. -/
theorem read_node_ids_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_node_ids_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ ns l' nv q,
      readNodeIdsN (ofBytes l) c = { ok := 1, val := ns, rest := ofBytes l' } ∧
      r = .tuple [nv, q] ∧ RepNatList h' ns nv ∧ Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_node_ids_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readNodeIdsN], h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepNatList
      rw [fieldNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) h1
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_node_ids_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xid, xi1, m2, _, vsub, xrest, xi2, m3, _, h2, h3, h4, h5, h6, h7, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    · obtain ⟨rfl, b0, b1, l1, rfl, rfl, q1⟩ := vk_u16_step hs h2
      obtain rfl := natV_sub_one h3
      obtain ⟨ext, ns, l', nv, q, hmir, hrr, hrep, hq⟩ := ih (Nat.lt_of_succ_lt hc) q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst h6 h7 h5
      refine ⟨ext.trans (Heap.Extends.snoc _ _), .cons (u16 b0 b1) ns, l', _, _, ?_, rfl, ?_,
        stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readNodeIdsN, readU16LE_bytes, hmir]
      · unfold RepNatList at hrep ⊢
        rw [fieldNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt65536 (u16_lt b0 b1)⟩ hrep

/-- **`read_sys_lookup(s)`** reads a multiplicity node and the argument nodes of a lookup: the
mirror's `readSysLookup`. -/
theorem read_sys_lookup_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_lookup" [s] h (.tuple [x, s']) m cs) :
    Heap.Extends h m ∧ ∃ lk l', readSysLookup (ofBytes l) = { ok := 1, val := lk, rest := ofBytes l' } ∧
      RepSysLookup m lk x ∧ Stream m l' s' := by
  obtain ⟨m1, _, xm, xi1, m2, _, xac, xi2, m3, _, xargs, xi3, h1, h2, h3, h4, h5, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_lookup».obs ev
  obtain ⟨rfl, b0, b1, l1, rfl, rfl, q1⟩ := vk_u16_step hs h1
  obtain ⟨rfl, c0, c1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h2
  obtain ⟨ext, ns, l', nv, q, hmir, hrr, hrep, hq⟩ :=
    read_node_ids_n_obs _ (canon_of_lt65536 (u16_lt c0 c1)) q2 h3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
  obtain ⟨rfl, rfl⟩ := hrr
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h4
  obtain ⟨rfl, rfl⟩ := h4
  subst h5
  refine ⟨ext, { multNode := u16 b0 b1, args := ns }, l', ?_,
    ⟨_, rfl, canon_of_lt65536 (u16_lt b0 b1), hrep⟩, hq⟩
  simp [readSysLookup, readU16LE_bytes, hmir]

/-- **`read_sys_lookups_n(s, c)`** reads `c` lookups: the mirror's `readSysLookupsN`. -/
theorem read_sys_lookups_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_lookups_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ lks l' lv q,
      readSysLookupsN (ofBytes l) c = { ok := 1, val := lks, rest := ofBytes l' } ∧
      r = .tuple [lv, q] ∧ RepSysLookupList h' lks lv ∧ Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_lookups_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readSysLookupsN], h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepSysLookupList
      rw [sysLookupNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) h1
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_lookups_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xx, xj, m2, _, vsub, xrest, xj2, m3, _, h2, h3, h4, h5, h6, h7, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    · obtain ⟨ext1, lk, l1, hmir1, hlk, q1⟩ := read_sys_lookup_step hs h2
      obtain rfl := natV_sub_one h3
      obtain ⟨ext2, lks, l', lv, q, hmir, hrr, hrep, hq⟩ := ih (Nat.lt_of_succ_lt hc) q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst h6 h7 h5
      refine ⟨ext1.trans (ext2.trans (Heap.Extends.snoc _ _)), .cons lk lks, l', _, _, ?_, rfl,
        ?_, stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readSysLookupsN, hmir1, hmir]
      · unfold RepSysLookupList at hrep ⊢
        rw [sysLookupNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repSysLookup_mono (repSysLookup_mono ext2 hlk) hrep

/-! ## Lookup groups and popcounts -/

/-- **`lookup_groups_count(n, rem, k)`** is the mirror's `lookupGroupsCount` while
`rem < k`. -/
theorem lookup_groups_count_obs : ∀ (n : Nat) {rem k : Nat} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon n → rem < k → k < 4294967296 →
    ObsFn W "SystemDeserialize::lookup_groups_count" [natV n, natV rem, natV k] h r h' cs →
    r = natV (lookupGroupsCount n rem k) ∧ h' = h := by
  intro n
  induction n with
  | zero =>
    intro rem k r h h' cs _ _ _ ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_groups_count».obs ev with
      ⟨_, h2, h3, _⟩ | ⟨_, _, _, _, h1, _, _, _, _, _, _⟩ | ⟨_, _, _, h1, _, _, _, _, _⟩
    · subst h2 h3
      simp [lookupGroupsCount]
    · exact absurd (by simp) h1
    · exact absurd (by simp) h1
  | succ n ih =>
    intro rem k r h h' cs hn hrk hk ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_groups_count».obs ev with
      ⟨h1, _, _, _⟩ | ⟨y, _, v1, v2, _, h2, h3, h4, h5, h6, _⟩ |
      ⟨_, v1, v2, _, h2, h3, h4, h5, _⟩
    · exact absurd h1 (natV_succ_ne_zero hn)
    · have hrem : rem = 0 := natCast_eq_zero (canon_of_lt32 (by omega)) (Value.field.inj h2)
      subst hrem
      obtain rfl := natV_sub_one h3
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl := natV_sub_one h4
      obtain ⟨rfl, rfl⟩ := ih (Nat.lt_of_succ_lt hn) (by omega) hk h5
      simp only [natV, add_field, Except.ok.injEq] at h6
      subst h6
      refine ⟨?_, rfl⟩
      simp only [lookupGroupsCount, Nat.add_sub_cancel, natV]
      congr 1
      push_cast
      ring
    · obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := by
        rcases rem with _ | rem'
        · exact absurd (by simp) h2
        · exact ⟨rem', rfl⟩
      obtain rfl := natV_sub_one h3
      obtain rfl := natV_sub_one h4
      obtain ⟨rfl, rfl⟩ := ih (Nat.lt_of_succ_lt hn) (by omega) hk h5
      exact ⟨by simp [lookupGroupsCount], rfl⟩

theorem bytePopcount_eq (b : Nat) :
    bytePopcount b = b % 2 + b / 2 % 2 + b / 4 % 2 + b / 8 % 2 + b / 16 % 2 + b / 32 % 2 +
      b / 64 % 2 + b / 128 % 2 := by
  simp only [bytePopcount]
  omega

/-- **`byte_popcount(b)`** is the mirror's `bytePopcount`. -/
theorem byte_popcount_obs {b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "SystemDeserialize::byte_popcount" [byteV b] h r h' cs) :
    r = natV (bytePopcount b.toNat) ∧ h' = h := by
  obtain ⟨v, m, _, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::byte_popcount».obs ev
  obtain ⟨rfl, rfl⟩ := bitDecomposition_obs h1
  obtain rfl := (Except.ok.inj h2).symm
  obtain rfl := (Except.ok.inj h3).symm
  obtain rfl := (Except.ok.inj h5).symm
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h11).symm
  obtain rfl := (Except.ok.inj h13).symm
  obtain rfl := (Except.ok.inj h16).symm
  rw [add_field] at h4; cases h4
  rw [add_field] at h6; cases h6
  rw [add_field] at h8; cases h8
  rw [add_field] at h10; cases h10
  rw [add_field] at h12; cases h12
  rw [add_field] at h14; cases h14
  rw [add_field] at h17; cases h17
  refine ⟨?_, h15⟩
  simp only [natV, bytePopcount_eq]
  congr 1
  push_cast
  ring

/-! ## The preprocessed commitment and indices -/

theorem byte_eq_of_field {b : UInt8} {n : Nat} (hn : n < 256)
    (h : (n : F) = (b.toNat : F)) : b.toNat = n :=
  (natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by have := b.toNat_lt; omega)) h).symm

theorem natV_add_one {c : Nat} {v : SourceValue F}
    (h : evalBinOp .add (natV c) (.field 1 : SourceValue F) = .ok v) : v = natV (c + 1) := by
  simp only [natV, add_field, Except.ok.injEq] at h
  rw [← h]
  congr 1
  push_cast
  ring

/-- **`read_opt_commit(s)`** reads the preprocessed commitment: the mirror's `readOptCommit`. -/
theorem read_opt_commit_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_opt_commit" [s] h (.tuple [x, s']) m cs) :
    Heap.Extends h m ∧ ∃ oc l', readOptCommit (ofBytes l) = { ok := 1, val := oc, rest := ofBytes l' } ∧
      RepOptCommit m oc x ∧ Stream m l' s' := by
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_opt_commit».obs ev with
    ⟨m1, _, xtag, xj, m2, _, h1, h2, h3, h4, _⟩ |
    ⟨m1, _, xtag, xj, m2, _, m3, _, xn, xj1, m4, _, xc, xj2, h1, h2, h3, h4, h5, h6, h7, _⟩
  · obtain ⟨rfl, b, l1, rfl, rfl, q1⟩ := vk_u8_step hs h1
    obtain ⟨hb, rfl⟩ := toField_obs h2
    have hb0 : b.toNat = 0 := byte_eq_of_field (n := 0) (by omega) (by simpa using Value.field.inj hb)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
    obtain ⟨rfl, rfl⟩ := h3
    subst h4
    refine ⟨Heap.Extends.refl _, .noCommit, l1, ?_, rfl, q1⟩
    simp [readOptCommit, readU8_cons, hb0]
  · obtain ⟨rfl, b, l1, rfl, rfl, q1⟩ := vk_u8_step hs h1
    obtain ⟨hb, rfl⟩ := toField_obs h2
    have hb1 : b.toNat = 1 := byte_eq_of_field (n := 1) (by omega) (by simpa using Value.field.inj hb)
    obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
    have hn1 : u16 b0 b1 = 1 :=
      natCast_inj (canon_of_lt65536 (u16_lt b0 b1)) (canon_of_lt32 (by omega))
        (by simpa using Value.field.inj h4)
    rw [hn1] at h5
    obtain ⟨ext, ds, l', cv, q, hmir, hrr, hrep, hq⟩ := read_vk_cap_n_obs 1 (canon_of_lt32 (by omega)) q2 h5
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
    obtain ⟨rfl, rfl⟩ := hrr
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h6
    obtain ⟨rfl, rfl⟩ := h6
    subst h7
    refine ⟨ext, .someCommit ds, l', ?_, ⟨_, rfl, hrep⟩, hq⟩
    simp [readOptCommit, readU8_cons, hb1, readU16LE_bytes, hn1, hmir]

/-- **`read_opt_idx_n(s, n, cnt, has_commit)`** reads `n` optional preprocessed indices, the
present ones numbered from `cnt`: the mirror's `readOptIdxN`. -/
theorem read_opt_idx_n_obs : ∀ (n : Nat) {cnt hc : Nat} {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon (cnt + n) → hc ≤ 1 → Stream h l s →
    ObsFn W "SystemDeserialize::read_opt_idx_n" [s, natV n, natV cnt, natV hc] h r h' cs →
    Heap.Extends h h' ∧ ∃ is l' iv q,
      readOptIdxN (ofBytes l) hc n cnt = { ok := 1, val := is, rest := ofBytes l' } ∧
      r = .tuple [iv, q] ∧ RepOptIdxList h' is iv ∧ Stream h' l' q := by
  intro n
  induction n with
  | zero =>
    intro cnt hc l s r h h' cs _ _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_opt_idx_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readOptIdxN], h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepOptIdxList
      rw [optIdxNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) h1
    · exact absurd (by simp) h1
  | succ n ih =>
    intro cnt hc l s r h h' cs hcn hc1 hs ev
    have hn : Canon (n + 1) := by unfold Canon at hcn ⊢; omega
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_opt_idx_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xj, m2, _, vsub, xrest, xj2, m3, _, h2, h3, h4, h5, h6, h7, _⟩ |
      ⟨m1, _, xv, xj, m2, _, vsub, vadd, xrest, xj2, m3, _, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, _⟩
    · exact absurd h1 (natV_succ_ne_zero hn)
    · obtain ⟨rfl, b0, b1, l1, rfl, hv, q1⟩ := vk_u16_step hs h2
      have hu : u16 b0 b1 = 65535 :=
        (natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt65536 (u16_lt b0 b1))
          (by simpa using Value.field.inj hv)).symm
      obtain rfl := natV_sub_one h3
      obtain ⟨ext, is, l', iv, q, hmir, hrr, hrep, hq⟩ :=
        ih (by unfold Canon at hcn ⊢; omega) hc1 q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst h6 h7 h5
      refine ⟨ext.trans (Heap.Extends.snoc _ _), .cons .noIdx is, l', _, _, ?_, rfl, ?_,
        stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readOptIdxN, readU16LE_bytes, hu, hmir]
      · unfold RepOptIdxList at hrep ⊢
        rw [optIdxNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repOptIdx_mono (x := OptIdx.noIdx) ⟨rfl, trivial⟩ hrep
    · obtain ⟨rfl, b0, b1, l1, rfl, rfl, q1⟩ := vk_u16_step hs h2
      have hu : u16 b0 b1 ≠ 65535 := fun e => h3 (by rw [e]; simp)
      have hhc : hc = 1 :=
        natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega))
          (by simpa using Value.field.inj h4)
      have hcnt : u16 b0 b1 = cnt :=
        natCast_inj (canon_of_lt65536 (u16_lt b0 b1)) (by unfold Canon at hcn ⊢; omega)
          (Value.field.inj h5)
      subst hhc
      obtain rfl := natV_sub_one h6
      obtain rfl := natV_add_one h7
      obtain ⟨ext, is, l', iv, q, hmir, hrr, hrep, hq⟩ :=
        ih (cnt := cnt + 1) (by unfold Canon at hcn ⊢; omega) hc1 q1 h8
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst h10 h11 h9
      refine ⟨ext.trans (Heap.Extends.snoc _ _), .cons (.someIdx (u16 b0 b1)) is, l', _, _, ?_,
        rfl, ?_, stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readOptIdxN, readU16LE_bytes, hcnt, show cnt ≠ 65535 from hcnt ▸ hu, hmir]
      · unfold RepOptIdxList at hrep ⊢
        rw [optIdxNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repOptIdx_mono (x := OptIdx.someIdx (u16 b0 b1))
          ⟨rfl, canon_of_lt65536 (u16_lt b0 b1)⟩ hrep

/-! ## The trailer -/

theorem isZero_obs {a : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field a] h r h' cs) :
    r = .field (if a = 0 then 1 else 0) ∧ h' = h :=
  MultiStarkSource.Aggregate.Rows.isZero_spec ev.erase

/-- `is_zero(n) = 1` on a canonical natural `n` is `n = 0`. -/
theorem isZero_natV {n : Nat} (hn : Canon n) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Fields::is_zero" [natV n] h r h' cs) :
    (r = .field 1 ↔ n = 0) ∧ (r = .field 0 ↔ n ≠ 0) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := isZero_obs ev
  have hz : ((n : F) = 0) ↔ n = 0 :=
    ⟨fun e => natCast_eq_zero hn e, fun e => by simp [e]⟩
  refine ⟨?_, ?_, rfl⟩ <;> by_cases h0 : n = 0 <;> simp [h0, hz]

/-- **`trailer_ranked(circuits, indices)`** checks the trailer shape and counts the preprocessed
indices: `trailerShapeOk = 1` and the mirror's `rankedCount`. -/
theorem trailer_ranked_obs : ∀ (cl : SysCircuitList) {il : OptIdxList} {cp ip r : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)}, RepSysCircuitList h cl cp → RepOptIdxList h il ip →
    ObsFn W "SystemDeserialize::trailer_ranked" [cp, ip] h r h' calls →
    trailerShapeOk cl il = 1 ∧ r = natV (rankedCount il) ∧ h' = h := by
  intro cl
  induction cl with
  | nil =>
    intro il cp ip r h h' calls hc hi ev
    unfold RepSysCircuitList at hc
    unfold RepOptIdxList at hi
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::trailer_ranked».obs ev with
      ⟨h1, h2, h3, h4, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _⟩
    · rcases repList_load hi h2 with ⟨hil, _⟩ | ⟨_, _, _, _, _, he, _⟩
      · cases il with
        | nil => exact ⟨by simp [trailerShapeOk], by subst h3; simp [rankedCount], h4⟩
        | cons _ _ => simp [OptIdxList.toL] at hil
      · injection he with _ hcon
        exact absurd hcon (by decide)
    · rcases repList_load hc h1 with ⟨_, he⟩ | ⟨_, _, _, _, hcl, _⟩
      · injection he with _ hcon
        exact absurd hcon (by decide)
      · simp [SysCircuitList.toL] at hcl
    · rcases repList_load hc h1 with ⟨_, he⟩ | ⟨_, _, _, _, hcl, _⟩
      · injection he with _ hcon
        exact absurd hcon (by decide)
      · simp [SysCircuitList.toL] at hcl
  | cons c cl ih =>
    intro il cp ip r h h' calls hc hi ev
    unfold RepSysCircuitList at hc
    unfold RepOptIdxList at hi
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::trailer_ranked».obs ev with
      ⟨h1, _, _, _, _⟩ |
      ⟨xcrest, xirest, xn, xnc, xz, xmd, xlks, xk, xmw, xpw, xph, xs2w, v, m, _, _, h1, h2, h3, h4,
        h5, _⟩ |
      ⟨xcrest, xirest, xn, xnc, xz, xmd, xlks, xk, xmw, xpw, xph, xs2w, xv, v, m, _, y, _, h1, h2,
        h3, h4, h5, h6, _⟩
    · rcases repList_load hc h1 with ⟨hcl, _⟩ | ⟨_, _, _, _, _, he, _⟩
      · simp [SysCircuitList.toL] at hcl
      · injection he with _ hcon
        exact absurd hcon (by decide)
    all_goals
      rcases repList_load hc h1 with ⟨hcl, _⟩ | ⟨c', cl', cv, crest, hcl, he, hrepc, hrest⟩
      · simp [SysCircuitList.toL] at hcl
      simp only [SysCircuitList.toL, List.cons.injEq] at hcl
      obtain ⟨rfl, hcl⟩ := hcl
      injection he with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨hcv, rfl⟩ := hargs
      obtain ⟨n, z, lk, hv, _, _, _, hcan⟩ := hrepc
      rw [hv] at hcv
      injection hcv with _ _ hfields
      simp only [List.cons.injEq, and_true] at hfields
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hfields
      rcases repList_load hi h2 with ⟨hil, he2⟩ | ⟨o, il', ov, irest, hil, he2, hrepo, hirest⟩
      · injection he2 with _ hcon
        exact absurd hcon (by decide)
      cases il with
      | nil => simp [OptIdxList.toL] at hil
      | cons o0 il0 =>
        simp only [OptIdxList.toL, List.cons.injEq] at hil
        obtain ⟨rfl, rfl⟩ := hil
        injection he2 with _ _ hargs2
        simp only [List.cons.injEq, and_true] at hargs2
        obtain ⟨hov, rfl⟩ := hargs2
        obtain ⟨hov', _⟩ := hrepo
        rw [hov'] at hov
        have hcl' : cl.toL = cl' := hcl
        subst hcl'
        cases o0 with
        | noIdx =>
          simp only [optIdxV] at hov
          first
          | (obtain ⟨hz1, _, rfl⟩ := isZero_natV hcan.2.2.2.2.2.1 h3
             have hph : c.prepHeight = 0 := hz1.mp h4
             obtain ⟨hok, hr, hh⟩ := ih hrest hirest h5
             exact ⟨by simp [trailerShapeOk, hph, hok], by rw [hr]; simp [rankedCount], hh⟩)
          | (injection hov with _ hcon; exact absurd hcon (by decide))
        | someIdx i =>
          simp only [optIdxV] at hov
          first
          | (obtain ⟨_, hz0, rfl⟩ := isZero_natV hcan.2.2.2.2.2.1 h3
             have hph : c.prepHeight ≠ 0 := hz0.mp h4
             obtain ⟨hok, rfl, hh⟩ := ih hrest hirest h5
             simp only [natV, add_field, Except.ok.injEq] at h6
             refine ⟨by simp [trailerShapeOk, hph, hok], ?_, hh⟩
             rw [← h6]
             simp only [rankedCount, natV]
             congr 1
             push_cast
             ring)
          | (injection hov with _ hcon; exact absurd hcon (by decide))

end Refine.SysDes
