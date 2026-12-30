import Aiur.Modules.Frontend
import Aiur.Library.Blake2b512Narrow
import Aiur.Artifact
import Aiur.Trace.Export
import Cryptix.B2M16
import MultiStark.Program
import MultiStark.FixedIxvmKey
import MultiStark.Modules.V7.FixedIxvmKeyV7
import MultiStark.Modules.V7.AggregateV7Package

/-! # Narrow-Tiling Protocol `v7` Fixed-VK Shrinker (`MultiStark.V7.FixedHopV7Full`)

Real 1-shard unary `Hop 2.5` Protocol `v7` (`Fp^5` + `BLAKE2b-512` + Stage-1 pinning)
shrinker program verifying a fixed layout-8 Protocol `v7` verifying key (such as the
`69`-circuit `aggregation-v7-a` or `aggregation-v7-c` root VK) and outputting a compact
`4–5`-circuit `Option B` mixed-compact `tiling2` `v7` proof whose VK fits 100% inside
existing `whir-prover` `Hop3RamLayout::new(true)`:

* Reuses `Aiur.Library.Blake2b512Narrow` (non-`inline` `Blake2b512::g_fn` wide unit +
  inlined `Blake2b512::blake2b_round`, formally proved bit-for-bit equivalent to
  `Aiur.Library.Blake2b512` and sound/complete over Goldilocks).
* Overrides `MmcsV7::b2_compress_p` locally (without modifying `MmcsV7.lean` or any
  pinned `aggregation-v7*` key) so 100% of BLAKE2b-512 compressions flow through
  `Blake2b512::g_fn`, completely eliminating the `1,264`-column `MmcsV7::b2_round2_m1`.
* Reuses `FixedIxvmKeyV7` (4-way packed `key_node` holding all `171,231` nodes of
  `aggregation-v7-a` in `42,808 ≤ 65,536` rows) and `BatchVerifierV7`, dropping all
  `AggregationV7` Shapes `0..20` via reachability dead-code elimination.
* Entrypoint `FixedHopV7Full::verify_root(claim_digest_words: [Field; 16]) -> ()`:
  - Reads inner 1-shard `PinnedBatchProof` from IO channel `0` (key `0`),
  - Reads inner bincode claims (`Vec<Vec<Val>>`) from IO channel `2` (key `0`),
  - Asserts `claim_digest_words` matches all 64 bytes (16 LE `u32` Goldilocks limbs) of
    `BLAKE2b-512("ix/v7/vk/digest\0", flattened_claims)` (`PureVerifierV7.v7ClaimDigest64`),
  - At `W = 20`, 16 `Field` inputs yield 1 unchunked 20-element claim row
    `[bus_code, w0..w15, 0, 0, 0]` matching `PureVerifierV7.v7NumPublics = 20` and
    `Tiling2ClaimShape::validate(&[Val::ZERO; 16])`.
-/

namespace MultiStark.V7.FixedHopV7Full

open Aiur
open MultiStark.FixedIxvmKey

abbrev modulus := MultiStark.modulus
abbrev F := MultiStark.F

/-- Entrypoint name of the Protocol `v7` fixed-VK narrow-tiling shrinker. -/
def rootEntry : String := "FixedHopV7Full::verify_root"

/-- Library templates for `FixedHopV7Full` using `Aiur.Library.Blake2b512Narrow`
(non-`inline` `Blake2b512::g_fn` wide unit, `inline` `Blake2b512::blake2b_round`, NO `Blake3`). -/
def libraries : Modules.Program Nat :=
  Library.U32.templates
    |>.append Library.U64.declarations
    |>.append Library.List.declarations
    |>.append Library.Field.declarations
    |>.append Library.Bytes.declarations
    |>.append Library.Option.declarations
    |>.append Library.Field.Goldilocks.declarations
    |>.append Library.Field.GoldilocksExt5.declarations
    |>.append Library.Blake2b512Narrow.declarations

/-- Goldilocks specialization of `source` with `Blake2b512Narrow`. -/
def withLibraries (source : Modules.Program Nat) : Modules.Program F :=
  Library.U32.Goldilocks.program
    |>.append (Library.U64.specialize F MultiStark.u64_compatible_v7)
    |>.append (Library.List.declarations.toField F)
    |>.append (Library.Field.declarations.toField F)
    |>.append (Library.Bytes.declarations.toField F)
    |>.append (Library.Option.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (Library.Field.GoldilocksExt5.declarations.toField F)
    |>.append (Library.Blake2b512Narrow.declarations.toField F)
    |>.append (source.toField F)

private def b2SchedModule : Modules.Program Nat := aiur⟦
module B2Sched {
  type U64 = UInt64::U64;
  enum MList {
    End,
    Cons(Field, [&U64; 8], &MList),
  }
}
⟧

/-- Narrow-tiling override for `MmcsV7::b2_compress_p`: unpacks packed `Block128P`
and runs all 12 RFC 7693 rounds via `b2_half_val` + `Blake2b512::g_fn` wide units. -/
private def mmcsV7NarrowOverrides : Modules.Program Nat := aiur⟦
module MmcsV7 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type WordP = [Field; 2];
  type Block128P = [WordP; 16];

  inline fn wordp_to_u64(w: WordP) -> U64 {
    let lo_raw = hint::<[Field; 4]>("u32.bytes", w[0]);
    let (b0, b1) = UInt8::from_fields(lo_raw[0], lo_raw[1]);
    let (b2, b3) = UInt8::from_fields(lo_raw[2], lo_raw[3]);
    assert_eq!(UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
      + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3), w[0]);
    let hi_raw = hint::<[Field; 4]>("u32.bytes", w[1]);
    let (b4, b5) = UInt8::from_fields(hi_raw[0], hi_raw[1]);
    let (b6, b7) = UInt8::from_fields(hi_raw[2], hi_raw[3]);
    assert_eq!(UInt8::to_field(b4) + 256 * UInt8::to_field(b5)
      + 65536 * UInt8::to_field(b6) + 16777216 * UInt8::to_field(b7), w[1]);
    [b0, b1, b2, b3, b4, b5, b6, b7]
  }

  fn b2_finalize_ptr(vp_lo: &Digest64, vp_hi: &Digest64) -> &Digest64 {
    let lo = *(vp_lo);
    let hi = *(vp_hi);
    &([
      Blake2b512::u64_xor(lo[0], hi[0]),
      Blake2b512::u64_xor(lo[1], hi[1]),
      Blake2b512::u64_xor(lo[2], hi[2]),
      Blake2b512::u64_xor(lo[3], hi[3]),
      Blake2b512::u64_xor(lo[4], hi[4]),
      Blake2b512::u64_xor(lo[5], hi[5]),
      Blake2b512::u64_xor(lo[6], hi[6]),
      Blake2b512::u64_xor(lo[7], hi[7])
    ])
  }

  fn b2_make_mlist(mp: [&U64; 16]) -> &B2Sched::MList {
    let l24 = &(B2Sched::MList::End);
    let l23 = &(B2Sched::MList::Cons(1, [mp[1],  mp[12], mp[0],  mp[2],  mp[11], mp[7],  mp[5],  mp[3]],  l24));
    let l22 = &(B2Sched::MList::Cons(0, [mp[14], mp[10], mp[4],  mp[8],  mp[9],  mp[15], mp[13], mp[6]],  l23));
    let l21 = &(B2Sched::MList::Cons(0, [mp[8],  mp[9],  mp[10], mp[11], mp[12], mp[13], mp[14], mp[15]], l22));
    let l20 = &(B2Sched::MList::Cons(0, [mp[0],  mp[1],  mp[2],  mp[3],  mp[4],  mp[5],  mp[6],  mp[7]],  l21));
    let l19 = &(B2Sched::MList::Cons(0, [mp[15], mp[11], mp[9],  mp[14], mp[3],  mp[12], mp[13], mp[0]],  l20));
    let l18 = &(B2Sched::MList::Cons(0, [mp[10], mp[2],  mp[8],  mp[4],  mp[7],  mp[6],  mp[1],  mp[5]],  l19));
    let l17 = &(B2Sched::MList::Cons(0, [mp[12], mp[2],  mp[13], mp[7],  mp[1],  mp[4],  mp[10], mp[5]],  l18));
    let l16 = &(B2Sched::MList::Cons(0, [mp[6],  mp[15], mp[14], mp[9],  mp[11], mp[3],  mp[0],  mp[8]],  l17));
    let l15 = &(B2Sched::MList::Cons(0, [mp[5],  mp[0],  mp[15], mp[4],  mp[8],  mp[6],  mp[2],  mp[10]], l16));
    let l14 = &(B2Sched::MList::Cons(0, [mp[13], mp[11], mp[7],  mp[14], mp[12], mp[1],  mp[3],  mp[9]],  l15));
    let l13 = &(B2Sched::MList::Cons(0, [mp[0],  mp[7],  mp[6],  mp[3],  mp[9],  mp[2],  mp[8],  mp[11]], l14));
    let l12 = &(B2Sched::MList::Cons(0, [mp[12], mp[5],  mp[1],  mp[15], mp[14], mp[13], mp[4],  mp[10]], l13));
    let l11 = &(B2Sched::MList::Cons(0, [mp[4],  mp[13], mp[7],  mp[5],  mp[15], mp[14], mp[1],  mp[9]],  l12));
    let l10 = &(B2Sched::MList::Cons(0, [mp[2],  mp[12], mp[6],  mp[10], mp[0],  mp[11], mp[8],  mp[3]],  l11));
    let l9  = &(B2Sched::MList::Cons(0, [mp[14], mp[1],  mp[11], mp[12], mp[6],  mp[8],  mp[3],  mp[13]], l10));
    let l8  = &(B2Sched::MList::Cons(0, [mp[9],  mp[0],  mp[5],  mp[7],  mp[2],  mp[4],  mp[10], mp[15]], l9));
    let l7  = &(B2Sched::MList::Cons(0, [mp[2],  mp[6],  mp[5],  mp[10], mp[4],  mp[0],  mp[15], mp[8]],  l8));
    let l6  = &(B2Sched::MList::Cons(0, [mp[7],  mp[9],  mp[3],  mp[1],  mp[13], mp[12], mp[11], mp[14]], l7));
    let l5  = &(B2Sched::MList::Cons(0, [mp[10], mp[14], mp[3],  mp[6],  mp[7],  mp[1],  mp[9],  mp[4]],  l6));
    let l4  = &(B2Sched::MList::Cons(0, [mp[11], mp[8],  mp[12], mp[0],  mp[5],  mp[2],  mp[15], mp[13]], l5));
    let l3  = &(B2Sched::MList::Cons(0, [mp[1],  mp[12], mp[0],  mp[2],  mp[11], mp[7],  mp[5],  mp[3]],  l4));
    let l2  = &(B2Sched::MList::Cons(0, [mp[14], mp[10], mp[4],  mp[8],  mp[9],  mp[15], mp[13], mp[6]],  l3));
    let l1  = &(B2Sched::MList::Cons(0, [mp[8],  mp[9],  mp[10], mp[11], mp[12], mp[13], mp[14], mp[15]], l2));
    &(B2Sched::MList::Cons(0, [mp[0],  mp[1],  mp[2],  mp[3],  mp[4],  mp[5],  mp[6],  mp[7]],  l1))
  }

  -- Zero-runtime-row narrow carrier for `Blake2b512::g_fn`'s call channel so
  -- `tiling_export2` registers the channel in `present` when both
  -- `b2_step_2g_driver` and `Blake2b512::g_fn` are wide units.
  fn b2_g_fn_carrier() -> () {
    let z: U64 = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                  UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let _ = Blake2b512::g_fn(z, z, z, z, z, z);
    ()
  }

  -- 2-G-per-row 48-step BLAKE2b-512 driver calling non-inline `Blake2b512::g_fn`
  -- twice per row (`H = 2^24`, `width ≈ 240`, `32 GiB` 1x trace) while keeping
  -- `Blake2b512::g_fn` narrow (`H = 2^25`, `width ≈ 180`, `48 GiB` 1x trace) so
  -- EVERY individual circuit's coset block (`<= 66 GiB`) fits cleanly in 95.5 GiB
  -- Blackwell VRAM AND ALL 17 `Hop3RamLayout::new(true)` caps hold!
  fn b2_step_2g_driver(sub: Field, odd: Field, v: [U64; 16], ml: &B2Sched::MList) -> &Digest64 {
    let B2Sched::MList::Cons(is_last_ml, q, next) = *(ml);
    let (p0, p1, p2, p3, next_sub, next_odd, next_ml, rot_mode, is_done) = match sub {
      0 => { (q[0], q[1], q[2], q[3], 1, odd,     ml,   0,       0) },
      _ => { (q[4], q[5], q[6], q[7], 0, 1 - odd, next, 1 + odd, is_last_ml) },
    };
    let m0 = *(p0);
    let m1 = *(p1);
    let m2 = *(p2);
    let m3 = *(p3);
    let [a0, b0, c0, d0] = Blake2b512::g_fn(v[0], v[4], v[8],  v[12], m0, m1);
    let [a1, b1, c1, d1] = Blake2b512::g_fn(v[1], v[5], v[9],  v[13], m2, m3);
    let [r2a, r2b, r2c, r2d] = match sub {
      0 => { [v[10], v[11], c0, c1] },
      _ => { [c0, c1, v[10], v[11]] },
    };
    let [r1a, r1b, r1c, r1d, r3a, r3b, r3c, r3d] = match rot_mode {
      0 => { [v[6], v[7], b0,   b1,   v[14], v[15], d0,   d1] },
      1 => { [v[7], b0,   b1,   v[6], d1,    v[14], v[15], d0] },
      _ => { [b1,   v[6], v[7], b0,   v[15], d0,    d1,   v[14]] },
    };
    let nv: [U64; 16] = [
      v[2], v[3], a0, a1,
      r1a, r1b, r1c, r1d,
      r2a, r2b, r2c, r2d,
      r3a, r3b, r3c, r3d
    ];
    match is_done {
      1 => {
        let vlo: Digest64 = [nv[0], nv[1], nv[2], nv[3], nv[4], nv[5], nv[6], nv[7]];
        let vhi: Digest64 = [nv[8], nv[9], nv[10], nv[11], nv[12], nv[13], nv[14], nv[15]];
        b2_finalize_ptr(&vlo, &vhi)
      },
      _ => { b2_step_2g_driver(next_sub, next_odd, nv, next_ml) },
    }
  }

  fn b2_compress_p(h: Digest64, m: Block128P, t_lo: Field, is_last: Field) -> Digest64 {
    let iv_w = Blake2b512::iv();
    let raw_t = hint::<[Field; 4]>("u32.bytes", t_lo);
    let (tx0, tr0) = UInt8::xor_check_right(iv_w[4][0], raw_t[0]);
    let (tx1, tr1) = UInt8::xor_check_right(iv_w[4][1], raw_t[1]);
    let (tx2, tr2) = UInt8::xor_check_right(iv_w[4][2], raw_t[2]);
    let (tx3, tr3) = UInt8::xor_check_right(iv_w[4][3], raw_t[3]);
    assert_eq!(UInt8::to_field(tr0) + 256 * UInt8::to_field(tr1)
      + 65536 * UInt8::to_field(tr2) + 16777216 * UInt8::to_field(tr3), t_lo);
    let v12: U64 = [tx0, tx1, tx2, tx3, iv_w[4][4], iv_w[4][5], iv_w[4][6], iv_w[4][7]];
    let not_iv6: U64 = [UInt8::BYTE_148, UInt8::BYTE_66, UInt8::BYTE_190, UInt8::BYTE_4,
                        UInt8::BYTE_84, UInt8::BYTE_38, UInt8::BYTE_124, UInt8::BYTE_224];
    let v14 = match is_last {
      0 => { iv_w[6] },
      _ => { not_iv6 },
    };
    let mp: [&U64; 16] = [
      &(wordp_to_u64(m[0])),  &(wordp_to_u64(m[1])),
      &(wordp_to_u64(m[2])),  &(wordp_to_u64(m[3])),
      &(wordp_to_u64(m[4])),  &(wordp_to_u64(m[5])),
      &(wordp_to_u64(m[6])),  &(wordp_to_u64(m[7])),
      &(wordp_to_u64(m[8])),  &(wordp_to_u64(m[9])),
      &(wordp_to_u64(m[10])), &(wordp_to_u64(m[11])),
      &(wordp_to_u64(m[12])), &(wordp_to_u64(m[13])),
      &(wordp_to_u64(m[14])), &(wordp_to_u64(m[15]))
    ];
    let ml = b2_make_mlist(mp);
    let v0: [U64; 16] = [
      h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
      iv_w[0], iv_w[1], iv_w[2], iv_w[3], v12, iv_w[5], v14, iv_w[7]
    ];
    let xp = b2_step_2g_driver(0, 0, v0, ml);
    let x = *(xp);
    [
      Blake2b512::u64_xor(h[0], x[0]),
      Blake2b512::u64_xor(h[1], x[1]),
      Blake2b512::u64_xor(h[2], x[2]),
      Blake2b512::u64_xor(h[3], x[3]),
      Blake2b512::u64_xor(h[4], x[4]),
      Blake2b512::u64_xor(h[5], x[5]),
      Blake2b512::u64_xor(h[6], x[6]),
      Blake2b512::u64_xor(h[7], x[7])
    ]
  }
}
⟧

/-- Narrow-tiling 1-element loop override for `ProofDeserializeV7::read_u64p_vec_n`
(replaces the 4-way unrolled wide-circuit version locally without touching
`ProofDeserializeV7.lean` or any pinned `aggregation-v7*` VK): as a wide unit it
shrinks from `803` nodes / `220` lookup_args to `~180` nodes / `~50` lookup_args
while eliminating `16.5M` narrow rows/shard so all circuits fit `<= 2^25` rows! -/
private def proofDeserializeV7NarrowOverrides : Modules.Program Nat := aiur⟦
module ProofDeserializeV7 {
  type U64P = [Field; 2];

  fn read_u64p_vec_n(i: Field, n: Field) -> (Lists::List<U64P>, Field) {
    match n {
      0 => { ((&(Lists::Node::Nil)), i) },
      _ => {
        let (x0, j0) = read_u64p_at(i);
        let (rest, j1) = read_u64p_vec_n(j0, n - 1);
        ((&(Lists::Node::Cons(x0, rest))), j1)
      },
    }
  }
}
⟧

/-- Narrow-tiling 1-element loop override for `PcsV7::ro_dot_base8`
(replaces the 8-way unrolled wide-circuit dot product locally without touching
`PcsV7.lean` or any pinned `aggregation-v7*` VK): as a tiny wide unit (`w ≈ 30`,
`4` lookups, `~133` `claimed`) it eliminates `32.8M` narrow places so `shards = 4`
fits BOTH `places <= 2^25` AND `claimed ~ 3,766 <= 4,096` with `330+` free slots! -/
private def pcsV7NarrowOverrides : Modules.Program Nat := aiur⟦
module PcsV7 {
  type Ext5 = GoldilocksExt5::Ext5;
  type U64P = [Field; 2];

  fn ro_dot_base8(p_x: Lists::List<U64P>, col_ws: Lists::List<Ext5>, acc: Ext5, len: Field) -> (Ext5, Field) {
    match (*(p_x)) {
      Lists::Node::Nil => { (acc, len) },
      Lists::Node::Cons(l0, r0) => {
        let &Lists::Node::Cons(w0, wr0) = col_ws;
        let v0 = ProofDeserializeV7::u64p_to_field(l0);
        let nacc: Ext5 = [
          acc[0] + v0 * w0[0], acc[1] + v0 * w0[1], acc[2] + v0 * w0[2],
          acc[3] + v0 * w0[3], acc[4] + v0 * w0[4]
        ];
        ro_dot_base8(r0, wr0, nacc, len + 1)
      },
    }
  }
}
⟧

/-- Entry module `FixedHopV7Full`: unary 1-shard Protocol `v7` fixed-VK shrinker
binding the full 64-byte `v7ClaimDigest64` (`[Field; 16]` LE `u32` limbs). -/
def entryModule : Modules.Program Nat := aiur⟦
module FixedHopV7Full {
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];

  -- Pack all 64 bytes of a `Digest64` into 16 little-endian `u32` Goldilocks fields.
  fn pack_digest64(d: Digest64) -> [Field; 16] {
    [
      Blake2b512::lo32(d[0]), Blake2b512::hi32(d[0]),
      Blake2b512::lo32(d[1]), Blake2b512::hi32(d[1]),
      Blake2b512::lo32(d[2]), Blake2b512::hi32(d[2]),
      Blake2b512::lo32(d[3]), Blake2b512::hi32(d[3]),
      Blake2b512::lo32(d[4]), Blake2b512::hi32(d[4]),
      Blake2b512::lo32(d[5]), Blake2b512::hi32(d[5]),
      Blake2b512::lo32(d[6]), Blake2b512::hi32(d[6]),
      Blake2b512::lo32(d[7]), Blake2b512::hi32(d[7])
    ]
  }

  -- Flatten one claim row (`Vec<Val>`) onto `tail` as 8 little-endian bytes per `Val`.
  fn flatten_claim_row(row: Lists::List<U64>, tail: Bytes::Stream) -> Bytes::Stream {
    match (*(row)) {
      Lists::Node::Nil => { tail },
      Lists::Node::Cons(x, rest) => {
        BatchVerifierV7::b8_onto(x, flatten_claim_row(rest, tail))
      },
    }
  }

  -- Flatten `claims : Vec<Vec<Val>>` onto an empty byte stream, matching
  -- `PureVerifierV7.v7ClaimDigest64` and `whir_prover::v7_claim_digest64`.
  fn flatten_claims(claims: Lists::List<Lists::List<U64>>) -> Bytes::Stream {
    match (*(claims)) {
      Lists::Node::Nil => { &(Lists::Node::Nil) },
      Lists::Node::Cons(row, rest) => {
        flatten_claim_row(row, flatten_claims(rest))
      },
    }
  }

  -- Unary 1-shard Protocol `v7` fixed-VK shrinker entrypoint (`Hop 2.5`):
  -- * Reads inner bincode claims from IO channel `2` (key `0`) and verifies
  --   `claim_digest_words` equals the 16 LE `u32` limbs of
  --   `BLAKE2b-512("ix/v7/vk/digest\0", flattened_claims)` (`v7ClaimDigest64`).
  -- * Reads the inner 1-shard `PinnedBatchProof` from IO channel `0` (key `0`),
  --   enforces exact byte length, `headers.length == 1`, full
  --   `FixedIxvmKeyV7::verify_batch_fixed` verification against the baked inner
  --   VK tables (including `RomAdmissionV7::assert_closure_pairs` and
  --   `assert_closure_widths_ok_fixed` for segmented ROM boundary messages),
  --   and `found == claims`.
  fn verify_root(claim_digest_words: [Field; 16]) -> () {
    let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, 0));
    let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
    let (claims, crest) = BatchVerifierV7::read_claims(cbytes);
    let Lists::Node::Nil = (*(crest));
    let flat_claims = flatten_claims(claims);
    let computed_claim_digest = ChallengerV7::hash_stream(TranscriptV7::init_v7_vk(), flat_claims);
    assert_eq!(pack_digest64(computed_claim_digest), claim_digest_words,
      "fixed-hop v7: inner claim_digest_64 mismatch");
    let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
    let (batch, stop) = ProofDeserializeV7::read_batch(idx);
    assert_eq!(stop, idx + len, "fixed-hop v7: trailing bytes after inner batch proof");
    let ProofDeserializeV7::BatchV7::Mk(headers, _messages, _proofs, _pinned) = batch;
    assert_eq!(Lists::length(headers), 1, "fixed-hop v7: inner batch must be 1-shard unary");
    let found = FixedIxvmKeyV7::verify_batch_fixed(batch);
    assert_eq!(BatchVerifierV7::assert_same_claims(found, claims), 1,
      "fixed-hop v7: inner batch claims mismatch");
    -- Keep narrow carrier `MmcsV7::b2_g_fn_carrier` reachable without executing it
    -- (`clen` is the non-zero byte length of bincode claims).
    match clen {
      0 => { MmcsV7::b2_g_fn_carrier() },
      _ => { () },
    }
  }
}
⟧

/-- Base Protocol `v7` verifier modules for `FixedHopV7Full` (NO `AggregationV7`,
NO `AggregateV7Entry`), with `MmcsV7::b2_compress_p` overridden to delegate to
`Blake2b512Narrow::g_fn` and `FixedIxvmKeyV7` + `FixedHopV7Full` appended. -/
def templateSource : Modules.Program Nat :=
  let mmcsOverrides := match mmcsV7NarrowOverrides.findModule? "MmcsV7" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  let pdOverrides := match proofDeserializeV7NarrowOverrides.findModule? "ProofDeserializeV7" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  let pcsOverrides := match pcsV7NarrowOverrides.findModule? "PcsV7" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  let base : Modules.Program Nat :=
    [MultiStark.Source.b2m16, MultiStark.Source.starkIO, b2SchedModule,
      V7.primitives, V7.transcriptV7, V7.mmcsV7, V7.pcsFriExt5,
      V7.proofDeserializeV7, V7.vkDigestV7, V7.systemDeserializeV7,
      V7.challengerV7, V7.mmcsMultiV7, V7.pcsV7, V7.romAdmissionV7,
      V7.batchVerifierV7, V7.fixedIxvmKeyV7, entryModule].foldl Modules.Program.append {}
  overrideModuleFns "PcsV7" pcsOverrides
    (overrideModuleFns "ProofDeserializeV7" pdOverrides
      (overrideModuleFns "MmcsV7" mmcsOverrides base))

-- Compile-time check of the unpopulated template against `Blake2b512Narrow` libraries.
#aiur_check libraries.append templateSource

/-- Exact compact table sizing summary for a parsed Protocol `v7` layout-8 inner VK. -/
structure InnerVkTableStats where
  circuits : Nat
  totalNodes : Nat
  packedNodeRows : Nat
  totalIds : Nat
  packedIdRows : Nat
  totalLookups : Nat
  tlimbRows : Nat
  prepCapRows : Nat
  hasCommit : Bool
  vkDigest64Hex : String
  deriving Repr

private def toHex (bs : ByteArray) : String :=
  String.join (bs.data.toList.map fun b =>
    let d := Nat.toDigits 16 b.toNat
    if d.length == 1 then s!"0{String.ofList d}" else String.ofList d)

/-- Inspect the `FixedIxvmKeyV7` compact table dimensions of any Protocol `v7` layout-8 VK.
Confirms 4-way packed `key_node` holds all nodes in `⌈totalNodes / 4⌉ ≤ 65,536` rows. -/
def innerVkTableStats (vkBytes : ByteArray) : Except String InnerVkTableStats := do
  let pk ← parseIxvmKeyV7 vkBytes
  let tbl := FlatIxvmTables.ofParsedV7 pk (Cryptix.B2M16.root vkBytes).toBytes
  pure {
    circuits := tbl.circuits.size
    totalNodes := tbl.nodes.size
    packedNodeRows := (tbl.nodes.size + 3) / 4
    totalIds := tbl.ids.size
    packedIdRows := (tbl.ids.size + 1) / 2
    totalLookups := tbl.lookups.size
    tlimbRows := tbl.tlimbs.size
    prepCapRows := tbl.prepCap.size
    hasCommit := tbl.hasCommit == 1
    vkDigest64Hex := toHex pk.vkDigestBytes
  }

/-- Populate `FixedIxvmKeyV7`'s constants and compact (unpadded, exact active row count)
tables inside `templateSource` from a Protocol `v7` layout-8 inner verifying key and its
64-byte `B2M16` digest.

Unlike wide `aggregation-v7-a` (which pads each map onto `{2^16, 2^12}`), `tiling_export2`
packs every called map into one single `Compact.ofMaps` table; using exact active row counts
(`42,808` rows for `aggregation-v7-a`'s `171,231` nodes) eliminates wasted zero rows and
enforces tight table-index bounds in-circuit. -/
def sourceWithInnerVkFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program Nat) := do
  unless digestBytes.size == 64 do
    .error s!"fixed-hop v7: expected 64-byte B2M16 digest, got {digestBytes.size}"
  let pk ← parseIxvmKeyV7 vkBytes
  let tbl := FlatIxvmTables.ofParsedV7 pk digestBytes
  unless tbl.nodes.size < 67108864 && tbl.ids.size < 33554432 &&
      tbl.lookups.size < 4294967296 do
    .error "fixed-hop v7: table row count exceeds packed index bound"
  let templates ← match V7.sysNodeTemplatesV7.modules.findSome? fun m => match m.body with
      | .definitions d => d.program.tables.find? (·.name == "node_templates")
      | _ => none with
    | some t => .ok t.rows.toArray
    | none => .error "fixed-hop v7: missing sysNodeTemplatesV7"
  let nodeRowsArr := (← tbl.nodes.toList.mapM (instantiateSysNode templates)).toArray
  let padNode ← instantiateSysNode templates (.const 0)
  let lit (n : Nat) : Generic.Expr Nat := .literal n
  let idxRows (count : Nat) : List (Generic.Expr Nat) :=
    (List.range count).map fun i => .tuple [lit i]
  let arrRow (vals : Array Nat) : Generic.Expr Nat := .array (vals.toList.map lit)
  let zeroArrRow (w : Nat) : Generic.Expr Nat := .array (List.replicate w (lit 0))

  -- 4-way packed `key_node` (exact active groups, at least 1).
  let nodeGroups := max 1 ((nodeRowsArr.size + 3) / 4)
  let packedNodeRows : List (Generic.Expr Nat) :=
    (List.range nodeGroups).map fun q =>
      let b := 4 * q
      .tuple [
        nodeRowsArr.getD b padNode,
        nodeRowsArr.getD (b + 1) padNode,
        nodeRowsArr.getD (b + 2) padNode,
        nodeRowsArr.getD (b + 3) padNode]

  -- 2-way packed `key_id` (exact active groups, at least 1).
  let idGroups := max 1 ((tbl.ids.size + 1) / 2)
  let packedIdRows : List (Generic.Expr Nat) :=
    (List.range idGroups).map fun q =>
      let b := 2 * q
      .array [lit (tbl.ids.getD b 0), lit (tbl.ids.getD (b + 1) 0)]

  -- Exact active rows for `key_lookup`, `key_circuit`, `key_tlimb`, and optional `key_prep_cap`.
  let lkCount := max 1 tbl.lookups.size
  let lkRows :=
    if tbl.lookups.isEmpty then [zeroArrRow 3]
    else tbl.lookups.toList.map fun lk =>
      .array [lit lk.multiplicity, lit lk.argBase, lit lk.argCount]

  let circCount := tbl.circuits.size
  let circRows := tbl.circuits.toList.map arrRow

  let tlimbCount := tbl.tlimbs.size
  let tlimbRows := tbl.tlimbs.toList.map arrRow

  let prepCapCount := tbl.prepCap.size
  let prepCapRows := tbl.prepCap.toList.map arrRow

  let nodeTy : Generic.Ty := .named "SystemDeserializeV7::SysNodeV7" []
  let tables : List (Generic.Table Nat) := [
    ⟨"node_inputs", .tuple [.field], idxRows nodeGroups⟩,
    ⟨"node_values", .tuple [nodeTy, nodeTy, nodeTy, nodeTy], packedNodeRows⟩,
    ⟨"id_inputs", .tuple [.field], idxRows idGroups⟩,
    ⟨"id_values", .array .field 2, packedIdRows⟩,
    ⟨"lookup_inputs", .tuple [.field], idxRows lkCount⟩,
    ⟨"lookup_values", .array .field 3, lkRows⟩,
    ⟨"circuit_inputs", .tuple [.field], idxRows circCount⟩,
    ⟨"circuit_values", .array .field 13, circRows⟩,
    ⟨"tlimb_inputs", .tuple [.field], idxRows tlimbCount⟩,
    ⟨"tlimb_values", .array .field 8, tlimbRows⟩,
    ⟨"prep_cap_inputs", .tuple [.field], idxRows prepCapCount⟩,
    ⟨"prep_cap_values", .array .field 8, prepCapRows⟩]
  let d := tbl.digestWords
  let consts : List (String × Nat) := [
    ("DIGEST_0", d.getD 0 0), ("DIGEST_1", d.getD 1 0),
    ("DIGEST_2", d.getD 2 0), ("DIGEST_3", d.getD 3 0),
    ("DIGEST_4", d.getD 4 0), ("DIGEST_5", d.getD 5 0),
    ("DIGEST_6", d.getD 6 0), ("DIGEST_7", d.getD 7 0),
    ("DIGEST_8", d.getD 8 0), ("DIGEST_9", d.getD 9 0),
    ("DIGEST_10", d.getD 10 0), ("DIGEST_11", d.getD 11 0),
    ("DIGEST_12", d.getD 12 0), ("DIGEST_13", d.getD 13 0),
    ("DIGEST_14", d.getD 14 0), ("DIGEST_15", d.getD 15 0),
    ("PARAMS_0", tbl.params.logBlowup),
    ("PARAMS_1", tbl.params.capHeight),
    ("PARAMS_2", tbl.params.logFinalPolyLen),
    ("PARAMS_3", tbl.params.maxLogArity),
    ("PARAMS_4", tbl.params.numQueries),
    ("PARAMS_5", tbl.params.commitPowBits),
    ("PARAMS_6", tbl.params.queryPowBits),
    ("CIRCUITS", tbl.circuits.size),
    ("TLIMBS", tbl.tlimbs.size),
    ("HAS_COMMIT", tbl.hasCommit),
    ("HAS_UNSEG_ROM", if pk.circuits.any circuitHasUnsegmentedRom then 1 else 0),
    ("MSG_LEN", pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3)]
  pure (patchFixedIxvmV7Module tables consts templateSource)

/-- Export-time Protocol `v7` fixed-VK shrinker source specialized to `vkBytes`. -/
def sourceWithInnerVk (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  sourceWithInnerVkFromDigest vkBytes (Cryptix.B2M16.root vkBytes).toBytes

/-- Goldilocks-instantiated `FixedHopV7Full` program specialized to `vkBytes`,
with unused `UInt8::byte_inputs` / `sum_inputs` tables pruned for compact `tiling_export2`. -/
def programWithInnerVk (vkBytes : ByteArray) : Except String (Modules.Program F) := do
  pure (V7.stripUnusedU8Tables (withLibraries (← sourceWithInnerVk vkBytes)))

/-- Source identity of the unpopulated `FixedHopV7Full` template. -/
def templateDigest : String :=
  aiur_eval% MultiStark.hexDigest (reprStr (V7.stripUnusedU8Tables (withLibraries templateSource)))

/-- Source-identity digest of `FixedHopV7Full` specialized to `vkBytes`. -/
def digestWithInnerVk (vkBytes : ByteArray) : Except String String := do
  let _ ← parseIxvmKeyV7 vkBytes
  let vkHex := toHex (Blake3.Rust.hash vkBytes).val
  pure (MultiStark.hexDigest (templateDigest ++ ":" ++ vkHex))

/-- Compile the `FixedHopV7Full` `.ixa` package (`stark-export export-trace --fixed-hop-v7 --inner-vk <vk>`).
Ungrouped (`groups := []`) by default so `tiling_export2` sees every chip individually,
including the non-`inline` `Blake2b512::g_fn` wide unit. -/
def compilePackage (vkBytes : ByteArray) (trace : Bool := true)
    (groups : List (String × List String) := []) : IO ByteArray := do
  let program ← IO.ofExcept (programWithInnerVk vkBytes)
  let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val program [rootEntry])
  let specialized ← IO.ofExcept
    (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
  let inlined ← IO.ofExcept
    (Inlining.prepareChecked specialized.program specialized.valid.1
      specialized.inlineNames prepared.entries)
  let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallelFromInlined modulus ZMod.val
        inlined.program inlined.valid.1 prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported modulus ZMod.val circuits)

end MultiStark.V7.FixedHopV7Full
