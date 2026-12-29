import IxCCAiurZkml.Common
import IxCCAiurZkml.Float.Fp32Spec
import IxCCAiurZkml.Float.Fp32Hinted
import Aiur.Library.U8
import Aiur.Library.Field

/-! # Typed `"fp.round.*"` Sub-Channel Adapter for IEEE-754 `FP32` RNE (`IxCCAiurZkml.Float.Fp32TypedHints`)

Additive typed-channel adapter splitting `Fp32Hinted`'s polymorphic `"fp.round"` channel
(which multiplexed 8 opcodes across 4 distinct key widths) into 10 dedicated fixed-arity
sub-channels so Rust `aiur::hints::HintChannels::insert_fixed::<IN, OUT>` closures bind
directly with **zero `HintEntry` map construction overhead** and **1 fewer field per hint key**:

| Typed Sub-Channel | Key Type (Width) | Output Type (Width) | Legacy `"fp.round"` Opcode |
|---|---|---|---|
| `"fp.round.u56"` | `Field` (1) | `[Field; 7]` (7) | `(0, x)` |
| `"fp.round.unpack"` | `Field` (1) | `[Field; 4]` (4) | `(1, w)` |
| `"fp.round.rne"` | `(Field, Field, Field)` (3) | `[Field; 8]` (8) | `(2, sr, n_val, e_off)` |
| `"fp.round.q_lsb"` | `Field` (1) | `[Field; 3]` (3) | `(3, q)` |
| `"fp.round.add_meta"` | `(Field, Field)` (2) | `[Field; 3]` (3) | `(4, a, b)` |
| `"fp.round.fma_meta"` | `(Field, Field, Field)` (3) | `[Field; 2]` (2) | `(5, a, b, c)` |
| `"fp.round.split_pow2"` | `(Field, Field)` (2) | `[Field; 2]` (2) | `(6, val, k)` |
| `"fp.round.mul"` | `(Field, Field)` (2) | `Field` (1) | `(7, 0, a, b, 0)` |
| `"fp.round.add"` | `(Field, Field)` (2) | `Field` (1) | `(7, 1, a, b, 0)` |
| `"fp.round.fma"` | `(Field, Field, Field)` (3) | `Field` (1) | `(7, 2, a, b, c)` |

**Soundness & Bit-Exact Equivalence to `Fp32Spec`:**
Proves a clean structural `SourceSemantics` simulation (`typed_evalFn_simulates_hinted`)
reducing every accepting `Fp32TypedHints` evaluation to an identical `Fp32Hinted` evaluation,
and composes directly with `Fp32Hinted`'s verified IEEE-754 RNE soundness theorems to prove
`fp32TypedHintsRne_sound` (exact bit-for-bit equivalence to `fp32MulRneSpec`, `fp32AddRneSpec`,
and `fp32FmaRneSpec` across all finite non-NaN inputs), plus `typed_channels_fixed_arity`
certifying that every hint site in `Emitted.program` has a unique fixed `(keyType, outputType)`
per channel name!

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or direct Mathlib imports;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Float.Fp32TypedHints

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml
open IxCCAiurZkml.Float.Fp32Spec

/-! ## Section 1: Fixed-Arity Channel Manifest -/

/-- Exact fixed-arity `(channel_name, key_width, output_width)` signature for Rust
`HintChannels::insert_fixed::<IN, OUT>` registration. -/
structure TypedChannelSpec where
  name : String
  keyWidth : Nat
  outWidth : Nat
  deriving DecidableEq, Repr

/-- All 10 fixed-arity `"fp.round.*"` sub-channels. -/
def channelSpecs : List TypedChannelSpec := [
  ⟨"fp.round.u56",        1, 7⟩,
  ⟨"fp.round.unpack",     1, 4⟩,
  ⟨"fp.round.rne",        3, 8⟩,
  ⟨"fp.round.q_lsb",      1, 3⟩,
  ⟨"fp.round.add_meta",   2, 3⟩,
  ⟨"fp.round.fma_meta",   3, 2⟩,
  ⟨"fp.round.split_pow2", 2, 2⟩,
  ⟨"fp.round.mul",        2, 1⟩,
  ⟨"fp.round.add",        2, 1⟩,
  ⟨"fp.round.fma",        3, 1⟩
]

theorem channelSpecs_names_nodup : (channelSpecs.map (·.name)).Nodup := by
  decide +kernel

/-! ## Section 2: Formal Aiur Circuit (`module Fp32TypedHints`) -/

def dependencies : Modules.Program Nat :=
  Aiur.Library.U8.templates.append Aiur.Library.Field.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module Fp32TypedHints {
  -- Range-check `0 <= x < 2^56` via 7 hinted little-endian bytes (`"fp.round.u56": 1 -> 7`).
  fn check_u56(x: Field) -> () {
    let b = hint::<[Field; 7]>("fp.round.u56", x);
    let (u0, u1) = UInt8::from_fields(b[0], b[1]);
    let (u2, u3) = UInt8::from_fields(b[2], b[3]);
    let (u4, u5) = UInt8::from_fields(b[4], b[5]);
    let u6 = UInt8::from_field(b[6]);
    constrain_eq!(x,
      UInt8::to_field(u0)
      + 256 * UInt8::to_field(u1)
      + 65536 * UInt8::to_field(u2)
      + 16777216 * UInt8::to_field(u3)
      + 4294967296 * UInt8::to_field(u4)
      + 1099511627776 * UInt8::to_field(u5)
      + 281474976710656 * UInt8::to_field(u6),
      "fp32 check_u56 recomposition");
  }

  inline fn check_lt_u56(x: Field, y: Field) -> () {
    check_u56(y - 1 - x)
  }

  inline fn check_le_u56(x: Field, y: Field) -> () {
    check_u56(y - x)
  }

  -- Exact `2^k` for `0 <= k < 64` via 1 `UInt8::raw_bit_decomposition` lookup + 6 degree-2 muls.
  fn pow2_u6(k: Field) -> Field {
    let bits = UInt8::raw_bit_decomposition(k);
    constrain_eq!(bits[6], 0, "fp32 pow2_u6 bit 6");
    constrain_eq!(bits[7], 0, "fp32 pow2_u6 bit 7");
    let p01 = (1 + bits[0]) * (1 + 3 * bits[1]);
    let p23 = (1 + 15 * bits[2]) * (1 + 255 * bits[3]);
    let p45 = (1 + 65535 * bits[4]) * (1 + 4294967295 * bits[5]);
    (p01 * p23) * p45
  }

  -- Check `0 <= q < 2^24` via 3 bytes (`"fp.round.q_lsb": 1 -> 3`) and return exact `lsb = q % 2`.
  fn check_q_lsb(q: Field) -> Field {
    let b = hint::<[Field; 3]>("fp.round.q_lsb", q);
    let b0_bits = UInt8::raw_bit_decomposition(b[0]);
    let (u1, u2) = UInt8::from_fields(b[1], b[2]);
    constrain_eq!(q, b[0] + 256 * UInt8::to_field(u1) + 65536 * UInt8::to_field(u2),
      "fp32 check_q_lsb recomposition");
    b0_bits[0]
  }

  -- Unpack a binary32 word `w` (`"fp.round.unpack": 1 -> 4`) into `[s, e, f, M, E_shifted, is_zero, is_255]`.
  fn unpack_fp32(w: Field) -> [Field; 7] {
    let b = hint::<[Field; 4]>("fp.round.unpack", w);
    let (u0, u1) = UInt8::from_fields(b[0], b[1]);
    let b2_bits = UInt8::raw_bit_decomposition(b[2]);
    let b3_bits = UInt8::raw_bit_decomposition(b[3]);
    constrain_eq!(w,
      UInt8::to_field(u0) + 256 * UInt8::to_field(u1) + 65536 * b[2] + 16777216 * b[3],
      "fp32 unpack recomposition");
    let e0 = b2_bits[7];
    let f_hi = b[2] - 128 * e0;
    let s = b3_bits[7];
    let e_hi = b[3] - 128 * s;
    let e = e0 + 2 * e_hi;
    let f = UInt8::to_field(u0) + 256 * UInt8::to_field(u1) + 65536 * f_hi;
    let e01 = e0 * b3_bits[0];
    let e23 = b3_bits[1] * b3_bits[2];
    let e45 = b3_bits[3] * b3_bits[4];
    let e67 = b3_bits[5] * b3_bits[6];
    let is_255 = (e01 * e23) * (e45 * e67);
    let z01 = (1 - e0) * (1 - b3_bits[0]);
    let z23 = (1 - b3_bits[1]) * (1 - b3_bits[2]);
    let z45 = (1 - b3_bits[3]) * (1 - b3_bits[4]);
    let z67 = (1 - b3_bits[5]) * (1 - b3_bits[6]);
    let is_sub = (z01 * z23) * (z45 * z67);
    let m = f + (1 - is_sub) * 8388608;
    let e_shifted = e + is_sub;
    let is_zero = is_sub * Fields::is_zero(f);
    [s, e, f, m, e_shifted, is_zero, is_255]
  }

  -- Right-shift (`0 <= sh <= 54`) exact RNE verification with explicit `(g, r_bit, s_tail)`.
  fn check_rne_right(
    n_val: Field, e_off: Field, eo: Field, fo: Field,
    e_trunc: Field, q: Field, g: Field, r_bit: Field, s_tail: Field, rem: Field, tail: Field
  ) -> () {
    let _ = UInt8::from_field(e_trunc);
    constrain_eq!(Fields::is_zero(e_trunc - 255), 0, "fp32 e_trunc < 255");
    let is_sub_t = Fields::is_zero(e_trunc);
    let e_trunc_off = e_trunc + is_sub_t + 150;
    let sh = e_trunc_off - e_off;
    let p_sh = pow2_u6(sh);
    check_le_u56(sh, 54);
    let q_max = pow2_u6(54 - sh);
    let lsb = check_q_lsb(q);
    check_lt_u56(q, q_max);
    let q_off = q - (1 - is_sub_t) * 8388608;
    check_u56(q_off);
    check_lt_u56(q_off, 8388608);
    check_u56(rem);
    check_lt_u56(rem, p_sh);
    constrain_eq!(n_val, q * p_sh + rem, "fp32 right-shift exact division");
    constrain_eq!(g * (g - 1), 0, "fp32 guard bit boolean");
    constrain_eq!(r_bit * (r_bit - 1), 0, "fp32 round bit boolean");
    constrain_eq!(s_tail * (s_tail - 1), 0, "fp32 sticky tail bit boolean");
    let _ = match sh {
      0 => {
        constrain_eq!(rem, 0, "fp32 sh=0 rem=0");
        constrain_eq!(g, 0, "fp32 sh=0 g=0");
        constrain_eq!(r_bit, 0, "fp32 sh=0 r_bit=0");
        constrain_eq!(s_tail, 0, "fp32 sh=0 s_tail=0");
        0
      },
      1 => {
        constrain_eq!(rem, g, "fp32 sh=1 rem=g");
        constrain_eq!(r_bit, 0, "fp32 sh=1 r_bit=0");
        constrain_eq!(s_tail, 0, "fp32 sh=1 s_tail=0");
        0
      },
      _ => {
        let quarter = p_sh / 4;
        check_u56(tail);
        check_lt_u56(tail, quarter);
        constrain_eq!(rem, g * (2 * quarter) + r_bit * quarter + tail,
          "fp32 guard/round/tail decomposition");
        constrain_eq!(s_tail, 1 - Fields::is_zero(tail), "fp32 sticky tail iff tail != 0");
        0
      },
    };
    let below_half = r_bit + s_tail - r_bit * s_tail;
    let inc = g * (below_half + lsb - below_half * lsb);
    let q_rnd = q + inc;
    let carry_sub = is_sub_t * Fields::is_zero(q_rnd - 8388608);
    let carry_norm = (1 - is_sub_t) * Fields::is_zero(q_rnd - 16777216);
    let carry = carry_sub + carry_norm;
    constrain_eq!(eo, e_trunc + carry, "fp32 rounded exponent");
    constrain_eq!(fo, (1 - carry) * (q_rnd - (1 - is_sub_t) * 8388608), "fp32 rounded fraction");
  }

  -- Unified 1-limb RNE rounding verification (`"fp.round.rne": 3 -> 8`).
  fn check_rne_1limb(sr: Field, n_val: Field, e_off: Field, so: Field, eo: Field, fo: Field) -> () {
    constrain_eq!(so, sr, "fp32 nonzero result sign");
    let [mode, e_trunc, q, g, r_bit, s_tail, rem, tail] =
      hint::<[Field; 8]>("fp.round.rne", (sr, n_val, e_off));
    let _ = match mode {
      0 => {
        check_rne_right(n_val, e_off, eo, fo, e_trunc, q, g, r_bit, s_tail, rem, tail);
        0
      },
      1 => {
        let _ = UInt8::from_field(e_trunc);
        constrain_eq!(Fields::is_zero(e_trunc - 255), 0, "fp32 lsh e_trunc < 255");
        let is_sub_t = Fields::is_zero(e_trunc);
        let e_trunc_off = e_trunc + is_sub_t + 150;
        let lsh = e_off - e_trunc_off;
        let p_l = pow2_u6(lsh);
        check_le_u56(1, lsh);
        check_le_u56(lsh, 23);
        let n_max = pow2_u6(24 - lsh);
        check_lt_u56(n_val, n_max);
        constrain_eq!(q, n_val * p_l, "fp32 exact left-shift");
        let q_off = q - (1 - is_sub_t) * 8388608;
        check_u56(q_off);
        check_lt_u56(q_off, 8388608);
        constrain_eq!(g, 0, "fp32 lsh g=0");
        constrain_eq!(r_bit, 0, "fp32 lsh r_bit=0");
        constrain_eq!(s_tail, 0, "fp32 lsh s_tail=0");
        constrain_eq!(eo, e_trunc, "fp32 lsh eo");
        constrain_eq!(fo, q_off, "fp32 lsh fo");
        0
      },
      2 => {
        check_le_u56(e_off, 96);
        constrain_eq!(eo, 0, "fp32 underflow eo=0");
        constrain_eq!(fo, 0, "fp32 underflow fo=0");
        0
      },
      3 => {
        check_le_u56(428, e_off);
        constrain_eq!(eo, 255, "fp32 overflow3 eo=255");
        constrain_eq!(fo, 0, "fp32 overflow3 fo=0");
        0
      },
      4 => {
        let k = 428 - e_off;
        let thresh = pow2_u6(k);
        check_le_u56(1, k);
        check_le_u56(k, 53);
        check_le_u56(thresh, n_val);
        constrain_eq!(eo, 255, "fp32 overflow4 eo=255");
        constrain_eq!(fo, 0, "fp32 overflow4 fo=0");
        0
      },
      _ => {
        constrain_eq!(0, 1, "fp32 invalid rounding mode");
        0
      },
    };
  }

  -- Helper: check `|a_val - b_val|` with sign selection for opposite-sign exact sum.
  fn check_opp_sign_1limb(
    sa: Field, a_val: Field, sb: Field, b_val: Field,
    e_off: Field, neg_d: Field, so: Field, eo: Field, fo: Field
  ) -> () {
    let _ = match a_val - b_val {
      0 => {
        constrain_eq!(so, 0, "fp32 cancellation +0 sign");
        constrain_eq!(eo, 0, "fp32 cancellation +0 exp");
        constrain_eq!(fo, 0, "fp32 cancellation +0 frac");
        0
      },
      _ => {
        constrain_eq!(neg_d * (neg_d - 1), 0, "fp32 neg_d boolean");
        let _ = match neg_d {
          0 => {
            let n_val = a_val - b_val;
            check_le_u56(1, n_val);
            check_lt_u56(n_val, 18014398509481984);
            check_rne_1limb(sa, n_val, e_off, so, eo, fo);
            0
          },
          _ => {
            let n_val = b_val - a_val;
            check_le_u56(1, n_val);
            check_lt_u56(n_val, 18014398509481984);
            check_rne_1limb(sb, n_val, e_off, so, eo, fo);
            0
          },
        };
        0
      },
    };
  }

  -- Verify IEEE-754 binary32 RNE `out == mul(a, b)` for finite non-NaN `a, b`.
  fn verify_fp32_mul(a: Field, b: Field, out: Field) -> Field {
    let [sa, _, _, ma, ea_s, za, a255] = unpack_fp32(a);
    let [sb, _, _, mb, eb_s, zb, b255] = unpack_fp32(b);
    let [so, eo, fo, _, _, _, o255] = unpack_fp32(out);
    constrain_eq!(a255, 0, "fp32 mul input a must be finite");
    constrain_eq!(b255, 0, "fp32 mul input b must be finite");
    constrain_eq!(o255 * fo, 0, "fp32 mul output must not be NaN");
    let sr = sa + sb - 2 * sa * sb;
    let z_prod = za + zb - za * zb;
    let _ = match z_prod {
      0 => {
        check_rne_1limb(sr, ma * mb, ea_s + eb_s, so, eo, fo);
        0
      },
      _ => {
        constrain_eq!(so, sr, "fp32 mul zero sign");
        constrain_eq!(eo, 0, "fp32 mul zero exp");
        constrain_eq!(fo, 0, "fp32 mul zero frac");
        0
      },
    };
    1
  }

  -- Verify IEEE-754 binary32 RNE `out == add(a, b)` (`"fp.round.add_meta": 2 -> 3`).
  fn verify_fp32_add(a: Field, b: Field, out: Field) -> Field {
    let [sa, ea, fa, ma, ea_s, za, a255] = unpack_fp32(a);
    let [sb, eb, fb, mb, eb_s, zb, b255] = unpack_fp32(b);
    let [so, eo, fo, _, _, _, o255] = unpack_fp32(out);
    constrain_eq!(a255, 0, "fp32 add input a must be finite");
    constrain_eq!(b255, 0, "fp32 add input b must be finite");
    constrain_eq!(o255 * fo, 0, "fp32 add output must not be NaN");
    let _ = match za {
      0 => {
        let _ = match zb {
          0 => {
            let [swap, far, neg_d] = hint::<[Field; 3]>("fp.round.add_meta", (a, b));
            constrain_eq!(swap * (swap - 1), 0, "fp32 add swap boolean");
            constrain_eq!(far * (far - 1), 0, "fp32 add far boolean");
            let [s_hi, e_hi, f_hi, m_hi, es_hi, s_lo, m_lo, es_lo] = match swap {
              0 => { [sa, ea, fa, ma, ea_s, sb, mb, eb_s] },
              _ => { [sb, eb, fb, mb, eb_s, sa, ma, ea_s] },
            };
            let d = es_hi - es_lo;
            check_u56(d);
            check_le_u56(d, 254);
            let _ = match far {
              0 => {
                check_le_u56(d, 26);
                let a_hi = m_hi * pow2_u6(d);
                let same_s = 1 - (s_hi + s_lo - 2 * s_hi * s_lo);
                let _ = match same_s {
                  0 => { check_opp_sign_1limb(s_hi, a_hi, s_lo, m_lo, es_lo + 150, neg_d, so, eo, fo); 0 },
                  _ => { check_rne_1limb(s_hi, a_hi + m_lo, es_lo + 150, so, eo, fo); 0 },
                };
                0
              },
              _ => {
                check_le_u56(27, d);
                constrain_eq!(so, s_hi, "fp32 add far sign");
                constrain_eq!(eo, e_hi, "fp32 add far exp");
                constrain_eq!(fo, f_hi, "fp32 add far frac");
                0
              },
            };
            0
          },
          _ => {
            constrain_eq!(so, sa, "fp32 add b=0 sign");
            constrain_eq!(eo, ea, "fp32 add b=0 exp");
            constrain_eq!(fo, fa, "fp32 add b=0 frac");
            0
          },
        };
        0
      },
      _ => {
        let _ = match zb {
          0 => {
            constrain_eq!(so, sb, "fp32 add a=0 sign");
            constrain_eq!(eo, eb, "fp32 add a=0 exp");
            constrain_eq!(fo, fb, "fp32 add a=0 frac");
            0
          },
          _ => {
            constrain_eq!(so, sa * sb, "fp32 add 0+0 sign");
            constrain_eq!(eo, 0, "fp32 add 0+0 exp");
            constrain_eq!(fo, 0, "fp32 add 0+0 frac");
            0
          },
        };
        0
      },
    };
    1
  }

  -- Verify IEEE-754 binary32 RNE single-rounding `out == fma(a, b, c)`
  -- (`"fp.round.fma_meta": 3 -> 2`, `"fp.round.split_pow2": 2 -> 2`).
  fn verify_fp32_fma(a: Field, b: Field, c: Field, out: Field) -> Field {
    let [sa, _, _, ma, ea_s, za, a255] = unpack_fp32(a);
    let [sb, _, _, mb, eb_s, zb, b255] = unpack_fp32(b);
    let [sc, ec, fc, mc, ec_s, zc, c255] = unpack_fp32(c);
    let [so, eo, fo, _, _, _, o255] = unpack_fp32(out);
    constrain_eq!(a255, 0, "fp32 fma input a must be finite");
    constrain_eq!(b255, 0, "fp32 fma input b must be finite");
    constrain_eq!(c255, 0, "fp32 fma input c must be finite");
    constrain_eq!(o255 * fo, 0, "fp32 fma output must not be NaN");
    let sp = sa + sb - 2 * sa * sb;
    let zp = za + zb - za * zb;
    let _ = match zp {
      0 => {
        let _ = match zc {
          0 => {
            let mp = ma * mb;
            let ep_off = ea_s + eb_s;
            let ec_off = ec_s + 150;
            let same_s = 1 - (sp + sc - 2 * sp * sc);
            let [fma_case, neg_d] = hint::<[Field; 2]>("fp.round.fma_meta", (a, b, c));
            let _ = match fma_case {
              0 => {
                let d = ec_off - ep_off;
                check_le_u56(52, d);
                check_le_u56(d, 402);
                constrain_eq!(so, sc, "fp32 fma far-c sign");
                constrain_eq!(eo, ec, "fp32 fma far-c exp");
                constrain_eq!(fo, fc, "fp32 fma far-c frac");
                0
              },
              1 => {
                let d = ec_off - ep_off;
                check_le_u56(30, d);
                check_le_u56(d, 51);
                let k = d - 24;
                let pk = pow2_u6(k);
                let [p_hi, p_rem] = hint::<[Field; 2]>("fp.round.split_pow2", (mp, k));
                check_u56(p_hi);
                check_lt_u56(p_hi, pow2_u6(48 - k));
                check_u56(p_rem);
                check_lt_u56(p_rem, pk);
                constrain_eq!(mp, p_hi * pk + p_rem, "fp32 fma mid-c split");
                let sp_st = 1 - Fields::is_zero(p_rem);
                let a_val = 2 * (mc * 16777216);
                let b_val = 2 * p_hi + sp_st;
                let _ = match same_s {
                  0 => { check_opp_sign_1limb(sc, a_val, sp, b_val, ec_off - 25, neg_d, so, eo, fo); 0 },
                  _ => { check_rne_1limb(sc, a_val + b_val, ec_off - 25, so, eo, fo); 0 },
                };
                0
              },
              2 => {
                let d = ec_off - ep_off;
                check_u56(d);
                check_le_u56(d, 29);
                let a_val = mc * pow2_u6(d);
                let _ = match same_s {
                  0 => { check_opp_sign_1limb(sc, a_val, sp, mp, ep_off, neg_d, so, eo, fo); 0 },
                  _ => { check_rne_1limb(sc, a_val + mp, ep_off, so, eo, fo); 0 },
                };
                0
              },
              3 => {
                let d = ep_off - ec_off;
                check_le_u56(1, d);
                check_le_u56(d, 5);
                let a_val = mp * pow2_u6(d);
                let _ = match same_s {
                  0 => { check_opp_sign_1limb(sp, a_val, sc, mc, ec_off, neg_d, so, eo, fo); 0 },
                  _ => { check_rne_1limb(sp, a_val + mc, ec_off, so, eo, fo); 0 },
                };
                0
              },
              4 => {
                let d = ep_off - ec_off;
                check_le_u56(6, d);
                check_le_u56(d, 26);
                let k = d - 3;
                let pk = pow2_u6(k);
                let [c_hi, c_rem] = hint::<[Field; 2]>("fp.round.split_pow2", (mc, k));
                check_u56(c_hi);
                check_lt_u56(c_hi, pow2_u6(24 - k));
                check_u56(c_rem);
                check_lt_u56(c_rem, pk);
                constrain_eq!(mc, c_hi * pk + c_rem, "fp32 fma mid-p split");
                let sc_st = 1 - Fields::is_zero(c_rem);
                let a_val = 16 * mp;
                let b_val = 2 * c_hi + sc_st;
                let _ = match same_s {
                  0 => { check_rne_1limb(sp, a_val - b_val, ep_off - 4, so, eo, fo); 0 },
                  _ => { check_rne_1limb(sp, a_val + b_val, ep_off - 4, so, eo, fo); 0 },
                };
                0
              },
              5 => {
                let d = ep_off - ec_off;
                check_le_u56(27, d);
                check_le_u56(d, 357);
                let a_val = 16 * mp;
                let _ = match same_s {
                  0 => { check_rne_1limb(sp, a_val - 1, ep_off - 4, so, eo, fo); 0 },
                  _ => { check_rne_1limb(sp, a_val + 1, ep_off - 4, so, eo, fo); 0 },
                };
                0
              },
              _ => {
                constrain_eq!(0, 1, "fp32 invalid fma case");
                0
              },
            };
            0
          },
          _ => {
            check_rne_1limb(sp, ma * mb, ea_s + eb_s, so, eo, fo);
            0
          },
        };
        0
      },
      _ => {
        let _ = match zc {
          0 => {
            constrain_eq!(so, sc, "fp32 fma p=0 sign");
            constrain_eq!(eo, ec, "fp32 fma p=0 exp");
            constrain_eq!(fo, fc, "fp32 fma p=0 frac");
            0
          },
          _ => {
            constrain_eq!(so, sp * sc, "fp32 fma 0+0 sign");
            constrain_eq!(eo, 0, "fp32 fma 0+0 exp");
            constrain_eq!(fo, 0, "fp32 fma 0+0 frac");
            0
          },
        };
        0
      },
    };
    1
  }

  -- Compute-and-verify hinted `FP32` RNE `mul` (`"fp.round.mul": 2 -> 1`).
  fn fp32_mul(a: Field, b: Field) -> Field {
    let out = hint::<Field>("fp.round.mul", (a, b));
    let _ = verify_fp32_mul(a, b, out);
    out
  }

  -- Compute-and-verify hinted `FP32` RNE `add` (`"fp.round.add": 2 -> 1`).
  fn fp32_add(a: Field, b: Field) -> Field {
    let out = hint::<Field>("fp.round.add", (a, b));
    let _ = verify_fp32_add(a, b, out);
    out
  }

  -- Compute-and-verify hinted `FP32` RNE `fma` (`"fp.round.fma": 3 -> 1`).
  fn fp32_fma(a: Field, b: Field, c: Field) -> Field {
    let out = hint::<Field>("fp.round.fma", (a, b, c));
    let _ = verify_fp32_fma(a, b, c, out);
    out
  }
}
⟧

def program : Modules.Program F :=
  (Aiur.Library.U8.source
    |>.append Aiur.Library.Field.declarations
    |>.append declarations).toField F

def publicEntries : List String := [
  "Fp32TypedHints::verify_fp32_mul",
  "Fp32TypedHints::verify_fp32_add",
  "Fp32TypedHints::verify_fp32_fma",
  "Fp32TypedHints::fp32_mul",
  "Fp32TypedHints::fp32_add",
  "Fp32TypedHints::fp32_fma"
]

/-! ## Section 3: Bijective Typed-Channel Hint Adapter (`typedHints`) -/

/-- Adapter forwarding any typed `"fp.round.*"` sub-channel call to a legacy `"fp.round"`
dispatcher (e.g. `Fp32Hinted.hints`), proving 1-to-1 functional equivalence between the
typed sub-channels and the legacy polymorphic channel. -/
def typedHintsFromLegacy
    (legacy : HintDispatcher F := Fp32Hinted.hints)
    (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "fp.round.u56", .field x =>
      legacy "fp.round" (.tuple [.field 0, .field x])
    | "fp.round.unpack", .field w =>
      legacy "fp.round" (.tuple [.field 1, .field w])
    | "fp.round.rne", .tuple [.field sr, .field nVal, .field eOff] =>
      legacy "fp.round" (.tuple [.field 2, .field sr, .field nVal, .field eOff])
    | "fp.round.q_lsb", .field q =>
      legacy "fp.round" (.tuple [.field 3, .field q])
    | "fp.round.add_meta", .tuple [.field a, .field b] =>
      legacy "fp.round" (.tuple [.field 4, .field a, .field b])
    | "fp.round.fma_meta", .tuple [.field a, .field b, .field c] =>
      legacy "fp.round" (.tuple [.field 5, .field a, .field b, .field c])
    | "fp.round.split_pow2", .tuple [.field v, .field k] =>
      legacy "fp.round" (.tuple [.field 6, .field v, .field k])
    | "fp.round.mul", .tuple [.field a, .field b] =>
      legacy "fp.round" (.tuple [.field 7, .field 0, .field a, .field b, .field 0])
    | "fp.round.add", .tuple [.field a, .field b] =>
      legacy "fp.round" (.tuple [.field 7, .field 1, .field a, .field b, .field 0])
    | "fp.round.fma", .tuple [.field a, .field b, .field c] =>
      legacy "fp.round" (.tuple [.field 7, .field 2, .field a, .field b, .field c])
    | _, _ => fallback channel key

/-- Default honest typed-channel `HintDispatcher F` for `Fp32TypedHints`. -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  typedHintsFromLegacy Fp32Hinted.hints fallback

/-! ## Section 4: Emitted Prepared Source & Fixed-Arity Channel Verification -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Float.Fp32TypedHints.Emitted program publicEntries true
end Emit

def source : Generic.Source F := ⟨Emitted.program, coreTables, tablesChecked⟩
abbrev W : SourceSemantics.World F := source.world

/- Collect all `(channel, outputType)` pairs appearing at `.hint` sites in an expression. -/
mutual
  def collectHintsExpr : Generic.Expr F → List (String × Generic.Ty)
    | .literal _ | .var _ | .global _ _ => []
    | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
    | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
      collectHintsList xs
    | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _
    | .store e | .load e | .neg e | .control _ e =>
      collectHintsExpr e
    | .letValue _ v b => collectHintsExpr v ++ collectHintsExpr b
    | .binary _ l r => collectHintsExpr l ++ collectHintsExpr r
    | .hint t k ch => (ch, t) :: collectHintsExpr k
    | .matchValue s arms => collectHintsExpr s ++ collectHintsArms arms

  def collectHintsList : List (Generic.Expr F) → List (String × Generic.Ty)
    | [] => []
    | e :: es => collectHintsExpr e ++ collectHintsList es

  def collectHintsArms : List (Generic.Pattern F × Generic.Expr F) → List (String × Generic.Ty)
    | [] => []
    | (_, e) :: rest => collectHintsExpr e ++ collectHintsArms rest
end

/-- Every hint site in `Fp32TypedHints.Emitted.program` targets a single fixed-arity
`"fp.round.*"` sub-channel (never polymorphic `"fp.round"`), with identical output type
across all call sites of the same channel name. -/
def allHintSitesFixedArity : Bool :=
  let sites := Emitted.program.functions.flatMap (fun f => collectHintsExpr f.body)
  sites.all fun (ch, ty) =>
    ch != "fp.round" &&
    sites.all fun (ch', ty') => if ch == ch' then ty == ty' else true

theorem typed_channels_fixed_arity : allHintSitesFixedArity = true := by
  decide +kernel

/-! ## Section 5: Structural Simulation Proof (`Fp32TypedHints` → `Fp32Hinted` → `Fp32Spec`) -/

/-- Exact function-name translation from `Fp32TypedHints::*` to `Fp32Hinted::*`. -/
def renameFn : String → String
  | "Fp32TypedHints::check_u56"            => "Fp32Hinted::check_u56"
  | "Fp32TypedHints::check_lt_u56"         => "Fp32Hinted::check_lt_u56"
  | "Fp32TypedHints::check_le_u56"         => "Fp32Hinted::check_le_u56"
  | "Fp32TypedHints::pow2_u6"              => "Fp32Hinted::pow2_u6"
  | "Fp32TypedHints::check_q_lsb"          => "Fp32Hinted::check_q_lsb"
  | "Fp32TypedHints::unpack_fp32"          => "Fp32Hinted::unpack_fp32"
  | "Fp32TypedHints::check_rne_right"      => "Fp32Hinted::check_rne_right"
  | "Fp32TypedHints::check_rne_1limb"      => "Fp32Hinted::check_rne_1limb"
  | "Fp32TypedHints::check_opp_sign_1limb" => "Fp32Hinted::check_opp_sign_1limb"
  | "Fp32TypedHints::verify_fp32_mul"      => "Fp32Hinted::verify_fp32_mul"
  | "Fp32TypedHints::verify_fp32_add"      => "Fp32Hinted::verify_fp32_add"
  | "Fp32TypedHints::verify_fp32_fma"      => "Fp32Hinted::verify_fp32_fma"
  | "Fp32TypedHints::fp32_mul"             => "Fp32Hinted::fp32_mul"
  | "Fp32TypedHints::fp32_add"             => "Fp32Hinted::fp32_add"
  | "Fp32TypedHints::fp32_fma"             => "Fp32Hinted::fp32_fma"
  | other                                  => other

/-- Map a typed sub-channel hint key expression back to the legacy `"fp.round"` key expression. -/
def wrapHintKey (ch : String) (k : Generic.Expr F) : Generic.Expr F :=
  match ch, k with
  | "fp.round.u56",        x                 => .tuple [.literal 0, x]
  | "fp.round.unpack",     w                 => .tuple [.literal 1, w]
  | "fp.round.rne",        .tuple [a, b, c]  => .tuple [.literal 2, a, b, c]
  | "fp.round.q_lsb",      q                 => .tuple [.literal 3, q]
  | "fp.round.add_meta",   .tuple [a, b]     => .tuple [.literal 4, a, b]
  | "fp.round.fma_meta",   .tuple [a, b, c]  => .tuple [.literal 5, a, b, c]
  | "fp.round.split_pow2", .tuple [a, b]     => .tuple [.literal 6, a, b]
  | "fp.round.mul",        .tuple [a, b]     => .tuple [.literal 7, .literal 0, a, b, .literal 0]
  | "fp.round.add",        .tuple [a, b]     => .tuple [.literal 7, .literal 1, a, b, .literal 0]
  | "fp.round.fma",        .tuple [a, b, c]  => .tuple [.literal 7, .literal 2, a, b, c]
  | _,                     e                 => e

/-- Map a typed sub-channel name back to `"fp.round"`. -/
def toHintedChannel (ch : String) : String :=
  if ch == "fp.round.u56" || ch == "fp.round.unpack" || ch == "fp.round.rne" ||
     ch == "fp.round.q_lsb" || ch == "fp.round.add_meta" || ch == "fp.round.fma_meta" ||
     ch == "fp.round.split_pow2" || ch == "fp.round.mul" || ch == "fp.round.add" ||
     ch == "fp.round.fma" then
    "fp.round"
  else ch

/- Structural expression translation from `Fp32TypedHints` to `Fp32Hinted`. -/
mutual
  def toHintedExpr : Generic.Expr F → Generic.Expr F
    | .literal x => .literal x
    | .var x => .var x
    | .global n t => .global n t
    | .tuple xs => .tuple (toHintedList xs)
    | .array xs => .array (toHintedList xs)
    | .repeat e n => .repeat (toHintedExpr e) n
    | .index e i => .index (toHintedExpr e) i
    | .slice e a b => .slice (toHintedExpr e) a b
    | .construct n ts c xs => .construct n ts c (toHintedList xs)
    | .constructAs ps t c xs => .constructAs ps t c (toHintedList xs)
    | .record h xs => .record h (toHintedList xs)
    | .member e f => .member (toHintedExpr e) f
    | .update ps xs => .update ps (toHintedList xs)
    | .builtin op xs => .builtin op (toHintedList xs)
    | .project e i => .project (toHintedExpr e) i
    | .letValue p v b => .letValue p (toHintedExpr v) (toHintedExpr b)
    | .store e => .store (toHintedExpr e)
    | .load e => .load (toHintedExpr e)
    | .hint t k ch => .hint t (wrapHintKey ch (toHintedExpr k)) (toHintedChannel ch)
    | .neg e => .neg (toHintedExpr e)
    | .binary op l r => .binary op (toHintedExpr l) (toHintedExpr r)
    | .call n ts xs =>
      .call (if (ts.getD []).isEmpty then renameFn n else n) ts (toHintedList xs)
    | .matchValue s arms => .matchValue (toHintedExpr s) (toHintedArms arms)
    | .control k e => .control k (toHintedExpr e)

  def toHintedList : List (Generic.Expr F) → List (Generic.Expr F)
    | [] => []
    | e :: es => toHintedExpr e :: toHintedList es

  def toHintedArms : List (Generic.Pattern F × Generic.Expr F) → List (Generic.Pattern F × Generic.Expr F)
    | [] => []
    | (p, e) :: rest => (p, toHintedExpr e) :: toHintedArms rest
end

mutual
  private theorem toHinted_constantExpr : (c : Constant F) →
      toHintedExpr (constantExpr c) = constantExpr c
    | .field _ => by simp [constantExpr, toHintedExpr]
    | .ptr _ a => Empty.elim a
    | .tuple cs => by
      simp only [constantExpr, toHintedExpr]
      exact congrArg Generic.Expr.tuple (toHinted_constantExprList cs)
    | .construct n c cs => by
      simp only [constantExpr, toHintedExpr]
      exact congrArg (Generic.Expr.construct n (some []) c) (toHinted_constantExprList cs)

  private theorem toHinted_constantExprList : (cs : List (Constant F)) →
      toHintedList (cs.map constantExpr) = cs.map constantExpr
    | [] => rfl
    | d :: ds => by
      simp only [List.map_cons, toHintedList, toHinted_constantExpr d, toHinted_constantExprList ds]
end

/- Syntactic check that a pattern/expression contains no `.global` constant references
and that all calls are plain (non-generic, non-`$`-prefixed). -/
mutual
  private def noGlobalPat : Generic.Pattern F → Bool
    | .literal _ => true
    | .wildcard => true
    | .bind _ => true
    | .global _ _ => false
    | .orElse l r _ => noGlobalPat l && noGlobalPat r
    | .load p => noGlobalPat p
    | .repeat p _ => noGlobalPat p
    | .tuple ps => noGlobalPatList ps
    | .array ps => noGlobalPatList ps
    | .record _ ps => noGlobalPatList ps
    | .construct _ _ ps => noGlobalPatList ps
    | .constructAs _ _ _ ps => noGlobalPatList ps

  private def noGlobalPatList : List (Generic.Pattern F) → Bool
    | [] => true
    | p :: ps => noGlobalPat p && noGlobalPatList ps
end

mutual
  private def noGlobalExpr : Generic.Expr F → Bool
    | .literal _ => true
    | .var _ => true
    | .global _ _ => false
    | .tuple xs => noGlobalExprList xs
    | .array xs => noGlobalExprList xs
    | .construct _ _ _ xs => noGlobalExprList xs
    | .constructAs _ _ _ xs => noGlobalExprList xs
    | .record _ xs => noGlobalExprList xs
    | .update _ xs => noGlobalExprList xs
    | .builtin _ xs => noGlobalExprList xs
    | .call n ts xs =>
      (n.toList.head? != some '$') && (ts.getD []).isEmpty && noGlobalExprList xs
    | .repeat e _ => noGlobalExpr e
    | .index e _ => noGlobalExpr e
    | .slice e _ _ => noGlobalExpr e
    | .member e _ => noGlobalExpr e
    | .project e _ => noGlobalExpr e
    | .store e => noGlobalExpr e
    | .load e => noGlobalExpr e
    | .hint _ e _ => noGlobalExpr e
    | .neg e => noGlobalExpr e
    | .control _ e => noGlobalExpr e
    | .letValue p v b => noGlobalPat p && noGlobalExpr v && noGlobalExpr b
    | .binary _ l r => noGlobalExpr l && noGlobalExpr r
    | .matchValue s arms => noGlobalExpr s && noGlobalArms arms

  private def noGlobalExprList : List (Generic.Expr F) → Bool
    | [] => true
    | e :: es => noGlobalExpr e && noGlobalExprList es

  private def noGlobalArms : List (Generic.Pattern F × Generic.Expr F) → Bool
    | [] => true
    | (p, e) :: rest => noGlobalPat p && noGlobalExpr e && noGlobalArms rest
end

mutual
  private theorem noGlobal_constantExpr : (c : Constant F) →
      noGlobalExpr (constantExpr c) = true
    | .field _ => by simp [constantExpr, noGlobalExpr]
    | .ptr _ a => Empty.elim a
    | .tuple cs => by simp [constantExpr, noGlobalExpr, noGlobal_constantExprList cs]
    | .construct _ _ cs => by simp [constantExpr, noGlobalExpr, noGlobal_constantExprList cs]

  private theorem noGlobal_constantExprList : (cs : List (Constant F)) →
      noGlobalExprList (cs.map constantExpr) = true
    | [] => rfl
    | d :: ds => by simp [noGlobalExprList, noGlobal_constantExpr d, noGlobal_constantExprList ds]
end

private theorem all_fns_noGlobal :
    Emitted.program.functions.all (fun f => noGlobalExpr f.body) = true := by
  decide +kernel

private theorem matchListWith_congr {α : Type}
    {f g : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (xs : List α) (vs : List (SourceValue F))
    (h : ∀ x ∈ xs, ∀ v, f x v = g x v) :
    matchListWith f xs vs = matchListWith g xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      simp only [matchListWith, h x List.mem_cons_self v]
      cases g x v with
      | error _ => rfl
      | ok opt => cases opt with
        | none => rfl
        | some _ => simp only [bind, Except.bind]; rw [ih vs' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem noGlobalPatList_mem : ∀ {ps : List (Generic.Pattern F)},
    noGlobalPatList ps = true → ∀ x ∈ ps, noGlobalPat x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    simp only [noGlobalPatList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact noGlobalPatList_mem h.2 x hx'

private theorem matchPattern_noGlobal_indep
    {c₁ c₂ : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
    {d₁ d₂ : Nat} {types : Types} {heap : Heap F} :
    ∀ (pat : Generic.Pattern F) (v : SourceValue F),
      noGlobalPat pat = true →
      matchPatternWith c₁ d₁ types heap pat v = matchPatternWith c₂ d₂ types heap pat v
  | .literal _, _, _ => by simp only [matchPatternWith]
  | .wildcard, _, _ => by simp only [matchPatternWith]
  | .bind _, _, _ => by simp only [matchPatternWith]
  | .global _ _, _, hng => by simp [noGlobalPat] at hng
  | .orElse l r _, v, hng => by
    simp only [noGlobalPat, Bool.and_eq_true] at hng
    simp only [matchPatternWith]
    rw [matchPattern_noGlobal_indep l v hng.1, matchPattern_noGlobal_indep r v hng.2]
  | .load p, v, hng => by
    simp only [noGlobalPat] at hng
    simp only [matchPatternWith]
    cases loadValue heap v with
    | error _ => rfl
    | ok v' => exact matchPattern_noGlobal_indep p v' hng
  | .tuple ps, v, hng => by
    change noGlobalPatList ps = true at hng
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_noGlobal_indep ps vs hng
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .array ps, v, hng => by
    change noGlobalPatList ps = true at hng
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_noGlobal_indep ps vs hng
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .«repeat» p n, v, hng => by
    change noGlobalPat p = true at hng
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · have hrep : ∀ (k : Nat) (ws : List (SourceValue F)),
            matchListWith (fun (_ : Unit) u => matchPatternWith c₁ d₁ types heap p u) (List.replicate k ()) ws =
            matchListWith (fun (_ : Unit) u => matchPatternWith c₂ d₂ types heap p u) (List.replicate k ()) ws := by
          intro k; induction k with
          | zero => intro ws; cases ws <;> rfl
          | succ k ihk =>
            intro ws; cases ws with
            | nil => rfl
            | cons w ws' =>
              simp only [List.replicate_succ, matchListWith]
              rw [matchPattern_noGlobal_indep p w hng]
              cases matchPatternWith c₂ d₂ types heap p w with
              | error _ => rfl
              | ok opt => cases opt with
                | none => rfl
                | some _ => simp only [bind, Except.bind]; rw [ihk ws']
        exact hrep n vs
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .record head ps, v, hng => by
    change noGlobalPatList ps = true at hng
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · simp only [bind, Except.bind, pure, Except.pure]
          exact matchListWith_congr _ vs fun child _ u => by
            cases child with
            | none => rfl
            | some q => exact matchPattern_noGlobal_indep q.val u (noGlobalPatList_mem hng q.val q.property)
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .construct t c ps, v, hng => by
    change noGlobalPatList ps = true at hng
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_noGlobal_indep ps vs hng
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .constructAs _ t c ps, v, hng => by
    change noGlobalPatList ps = true at hng
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_noGlobal_indep ps vs hng
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
termination_by pat _ _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem q.property; omega)

where
  matchPatternList_noGlobal_indep (ps : List (Generic.Pattern F)) (vs : List (SourceValue F))
      (hngl : noGlobalPatList ps = true) :
      matchListWith (fun p u => matchPatternWith c₁ d₁ types heap p.val u) ps.attach vs =
      matchListWith (fun p u => matchPatternWith c₂ d₂ types heap p.val u) ps.attach vs := by
    match ps, vs with
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | p :: ps', u :: us =>
      simp only [noGlobalPatList, Bool.and_eq_true] at hngl
      simp only [List.attach_cons, matchListWith]
      rw [matchPattern_noGlobal_indep p u hngl.1]
      cases hm : matchPatternWith c₂ d₂ types heap p u with
      | error _ => rfl
      | ok opt =>
        cases opt with
        | none => rfl
        | some bs =>
          simp only [bind, Except.bind]
          have hmap : ∀ (f : {x // x ∈ ps'} → SourceValue F → Except EvalError (Option (Environment F Nat)))
              (g : {x // x ∈ p :: ps'} → SourceValue F → Except EvalError (Option (Environment F Nat))),
              (∀ (x : {x // x ∈ ps'}) w, g ⟨x.val, List.mem_cons_of_mem _ x.property⟩ w = f x w) →
              ∀ (ys : List {x // x ∈ ps'}) (ws : List (SourceValue F)),
                matchListWith g (ys.map fun x => ⟨x.val, List.mem_cons_of_mem _ x.property⟩) ws =
                matchListWith f ys ws := by
            intro f g hfg ys
            induction ys with
            | nil => intro ws; cases ws <;> rfl
            | cons y ys' ihy =>
              intro ws; cases ws with
              | nil => rfl
              | cons w ws' =>
                simp only [List.map_cons, matchListWith, hfg y w]
                cases f y w with
                | error _ => rfl
                | ok opt => cases opt with
                  | none => rfl
                  | some _ => simp only [bind, Except.bind]; rw [ihy ws']
          rw [hmap (fun q w => matchPatternWith c₁ d₁ types heap q.val w)
                   (fun q w => matchPatternWith c₁ d₁ types heap q.val w) (fun _ _ => rfl) ps'.attach us,
              hmap (fun q w => matchPatternWith c₂ d₂ types heap q.val w)
                   (fun q w => matchPatternWith c₂ d₂ types heap q.val w) (fun _ _ => rfl) ps'.attach us,
              matchPatternList_noGlobal_indep ps' us hngl.2]
  termination_by sizeOf ps
  decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

private def toHintedFn (f : Generic.Function F) : Generic.Function F :=
  { f with name := renameFn f.name, body := toHintedExpr f.body }

private theorem all_fns_match_hinted_list :
    List.Forall (fun f =>
      Fp32Hinted.Emitted.program.findFunction? (renameFn f.name) = some (toHintedFn f) ∧
      f.typeParams = []) Emitted.program.functions := by
  dsimp only [Emitted.program, Emitted.functions, List.Forall]
  repeat (first | exact ⟨rfl, rfl⟩ | refine ⟨⟨rfl, rfl⟩, ?_⟩)

private theorem all_fns_match_hinted :
    ∀ f ∈ Emitted.program.functions,
      Fp32Hinted.Emitted.program.findFunction? (renameFn f.name) = some (toHintedFn f) ∧
      f.typeParams = [] :=
  List.forall_iff_forall_mem.mp all_fns_match_hinted_list

private theorem typed_nominals_eq_hinted :
    Emitted.program.nominals = Fp32Hinted.Emitted.program.nominals := rfl

private theorem map_name_fixed_and_not_hinted {name : String} {args : List (SourceValue F)}
    {row : Constant F} (hlook : lookupMap coreTables name args = .ok row) :
    renameFn name = name ∧ name ∉ Fp32Hinted.Emitted.program.functions.map (·.name) := by
  obtain ⟨m, _, hfind, -, -, -, -, -⟩ := Aiur.lookupMap_spec hlook
  unfold Aiur.Program.findMap? at hfind
  have hmem : m ∈ coreTables.maps := List.mem_of_find?_eq_some hfind
  have hmeq : m.name = name := eq_of_beq (List.find?_some (p := fun x : Aiur.MapDecl => x.name == name) hfind)
  have hmaps : ∀ mp ∈ coreTables.maps,
      renameFn mp.name = mp.name ∧ mp.name ∉ Fp32Hinted.Emitted.program.functions.map (·.name) := by
    decide +kernel
  rw [← hmeq]
  exact hmaps m hmem

private theorem enum?_eq_hinted :
    Emitted.program.enum? = Fp32Hinted.Emitted.program.enum? := by
  funext s
  unfold Generic.Program.enum? Generic.resolveEnum Generic.Program.findEnum?
  rw [typed_nominals_eq_hinted]

private theorem world_typed_eq : W.typed = Fp32Hinted.W.typed := by
  funext t c
  change Generic.hasType Emitted.program.enum? t c =
         Generic.hasType Fp32Hinted.Emitted.program.enum? t c
  rw [enum?_eq_hinted]

private theorem selectArm_toHinted {types : Types} {heap : Heap F} {v : SourceValue F}
    {arms : List (Generic.Pattern F × Generic.Expr F)}
    {bindings : Environment F Nat} {body : Generic.Expr F}
    (hng : noGlobalArms arms = true)
    (h : SourceSemantics.selectArm W types heap v arms = .ok (some (bindings, body))) :
    noGlobalExpr body = true ∧
    SourceSemantics.selectArm Fp32Hinted.W types heap v (toHintedArms arms) =
      .ok (some (bindings, toHintedExpr body)) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at h
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [noGlobalArms, Bool.and_eq_true] at hng
    simp only [SourceSemantics.selectArm, toHintedArms] at h ⊢
    have hmp : W.matchPattern types heap pat v = Fp32Hinted.W.matchPattern types heap pat v :=
      matchPattern_noGlobal_indep pat v hng.1.1
    rw [← hmp]
    cases hm : W.matchPattern types heap pat v with
    | error e => simp [hm, bind, Except.bind] at h
    | ok opt =>
      cases opt with
      | some bs =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hng.1.2, rfl, rfl⟩
      | none =>
        simp only [hm, bind, Except.bind] at h ⊢
        exact ih hng.2 h

private theorem eval_wrapHintKey {types : Types} {locals : Environment F Nat}
    {ch : String} {k : Generic.Expr F} {before after : Heap F} {v : SourceValue F}
    (hk : EvalExpr Fp32Hinted.W types locals k before v after) :
    ∃ v', EvalExpr Fp32Hinted.W types locals (wrapHintKey ch k) before v' after := by
  unfold wrapHintKey
  split
  · exact ⟨_, .tuple (.cons .literal (.cons hk .nil))⟩
  · exact ⟨_, .tuple (.cons .literal (.cons hk .nil))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hrest2 =>
          cases hrest2 with
          | cons hc hnil =>
            cases hnil
            exact ⟨_, .tuple (.cons .literal (.cons ha (.cons hb (.cons hc .nil))))⟩
  · exact ⟨_, .tuple (.cons .literal (.cons hk .nil))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hnil =>
          cases hnil
          exact ⟨_, .tuple (.cons .literal (.cons ha (.cons hb .nil)))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hrest2 =>
          cases hrest2 with
          | cons hc hnil =>
            cases hnil
            exact ⟨_, .tuple (.cons .literal (.cons ha (.cons hb (.cons hc .nil))))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hnil =>
          cases hnil
          exact ⟨_, .tuple (.cons .literal (.cons ha (.cons hb .nil)))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hnil =>
          cases hnil
          exact ⟨_, .tuple (.cons .literal (.cons .literal (.cons ha (.cons hb (.cons .literal .nil)))))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hnil =>
          cases hnil
          exact ⟨_, .tuple (.cons .literal (.cons .literal (.cons ha (.cons hb (.cons .literal .nil)))))⟩
  · cases hk with
    | tuple hargs =>
      cases hargs with
      | cons ha hrest =>
        cases hrest with
        | cons hb hrest2 =>
          cases hrest2 with
          | cons hc hnil =>
            cases hnil
            exact ⟨_, .tuple (.cons .literal (.cons .literal (.cons ha (.cons hb (.cons hc .nil)))))⟩
  · exact ⟨v, hk⟩

private theorem evalExit_wrapHintKey {types : Types} {locals : Environment F Nat}
    {ch : String} {k : Generic.Expr F} {before after : Heap F} {target : ExitTarget}
    {v : SourceValue F}
    (hk : EvalExit Fp32Hinted.W types locals k before target v after) :
    EvalExit Fp32Hinted.W types locals (wrapHintKey ch k) before target v after := by
  unfold wrapHintKey
  split
  · exact .fromTuple (.tail .literal (.head hk))
  · exact .fromTuple (.tail .literal (.head hk))
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.head ha))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail ha (.head hb)))
        | tail hb hrest2 =>
          cases hrest2 with
          | head hc => exact .fromTuple (.tail .literal (.tail ha (.tail hb (.head hc))))
          | tail _ hnil => cases hnil
  · exact .fromTuple (.tail .literal (.head hk))
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.head ha))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail ha (.head hb)))
        | tail _ hnil => cases hnil
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.head ha))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail ha (.head hb)))
        | tail hb hrest2 =>
          cases hrest2 with
          | head hc => exact .fromTuple (.tail .literal (.tail ha (.tail hb (.head hc))))
          | tail _ hnil => cases hnil
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.head ha))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail ha (.head hb)))
        | tail _ hnil => cases hnil
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.tail .literal (.head ha)))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail .literal (.tail ha (.head hb))))
        | tail _ hnil => cases hnil
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.tail .literal (.head ha)))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail .literal (.tail ha (.head hb))))
        | tail _ hnil => cases hnil
  · cases hk with
    | fromTuple hargs =>
      cases hargs with
      | head ha => exact .fromTuple (.tail .literal (.tail .literal (.head ha)))
      | tail ha hrest =>
        cases hrest with
        | head hb => exact .fromTuple (.tail .literal (.tail .literal (.tail ha (.head hb))))
        | tail hb hrest2 =>
          cases hrest2 with
          | head hc => exact .fromTuple (.tail .literal (.tail .literal (.tail ha (.tail hb (.head hc)))))
          | tail _ hnil => cases hnil
  · exact hk

private theorem ofSymbol_plain {s : String} (h : s.toList.head? ≠ some '$') :
    Generic.Instance.ofSymbol s = .ok ⟨s, []⟩ := by
  have := Generic.Instance.ofSymbol_symbol ⟨s, []⟩ (fun _ => h)
  simpa [Generic.Instance.symbol] using this

private theorem prepare_toHinted {name : String} {args : List (SourceValue F)}
    {types : Types} {locals : Environment F Nat} {body : Generic.Expr F}
    (hplain : name.toList.head? ≠ some '$')
    (hp : W.prepare name args = .ok (types, locals, body)) :
    noGlobalExpr body = true ∧
    Fp32Hinted.W.prepare (renameFn name) args = .ok (types, locals, toHintedExpr body) := by
  have hinst : Generic.Instance.ofSymbol name = .ok ⟨name, []⟩ := ofSymbol_plain hplain
  simp only [W, Fp32Hinted.W, source, Fp32Hinted.source, Generic.Source.world,
    Generic.sourceWorld] at hp ⊢
  cases hsf : Emitted.program.sourceFunction? name with
  | some sfn =>
    simp only [hsf] at hp
    unfold Generic.Program.sourceFunction? at hsf
    simp only [hinst, Except.toOption, bind, Option.bind] at hsf
    cases hfind : Emitted.program.findFunction? name with
    | none => simp [hfind] at hsf
    | some f =>
      simp only [hfind] at hsf
      unfold Generic.Program.findFunction? at hfind
      have hfMem : f ∈ Emitted.program.functions := List.mem_of_find?_eq_some hfind
      have hfName : f.name = name :=
        eq_of_beq (List.find?_some (p := fun x : Generic.Function F => x.name == name) hfind)
      subst hfName
      have hngF : noGlobalExpr f.body = true := List.all_eq_true.mp all_fns_noGlobal f hfMem
      obtain ⟨hgfind, hfTP⟩ := all_fns_match_hinted f hfMem
      have hinst2 : Generic.Instance.ofSymbol (renameFn f.name) = .ok ⟨renameFn f.name, []⟩ := by
        have hchk : Emitted.program.functions.all (fun fnDecl =>
            (renameFn fnDecl.name).toList.head? != some '$') = true := by decide +kernel
        have hne : (renameFn f.name).toList.head? ≠ some '$' := by
          have hok := List.all_eq_true.mp hchk f hfMem
          simpa using hok
        exact ofSymbol_plain hne
      have hfnEq : sfn = { types := [],
                           params := f.params.map fun x => (x.1, x.2.toCore),
                           body := f.body } := by
        simp [hfTP, Generic.arguments, pure, Except.pure, bind, Except.bind] at hsf
        exact hsf.symm
      have hsf2 : Fp32Hinted.Emitted.program.sourceFunction? (renameFn f.name) =
          some { types := [],
                 params := f.params.map fun x => (x.1, x.2.toCore),
                 body := toHintedExpr f.body } := by
        simp [Generic.Program.sourceFunction?, hinst2, hgfind, toHintedFn, hfTP, Generic.arguments,
          Except.toOption, pure, Except.pure, bind, Except.bind, Option.bind]
      rw [hsf2]
      rw [hfnEq] at hp
      simp only [Generic.SourceFunction.prepare, enum?_eq_hinted] at hp ⊢
      split at hp
      · rename_i hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        simp [hcond, hngF]
      · cases hp
  | none =>
    simp only [hsf] at hp
    cases hlook : lookupMap coreTables name args with
    | error e => simp [hlook, bind, Except.bind] at hp
    | ok row =>
      simp only [hlook, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      obtain ⟨hren, hnot2⟩ := map_name_fixed_and_not_hinted hlook
      have hsf2 : Fp32Hinted.Emitted.program.sourceFunction? (renameFn name) = none := by
        rw [hren]
        exact sourceFunction?_none_of_not_mem hinst hnot2
      rw [hsf2, hren, hlook]
      refine ⟨noGlobal_constantExpr row, ?_⟩
      simp [bind, Except.bind, pure, Except.pure, toHinted_constantExpr]

/-- Public simulation theorem: EVERY accepting derivation in `Fp32TypedHints.W` for a plain
(non-`$`-prefixed) entry simulates an accepting derivation in `Fp32Hinted.W` with identical
inputs, heap, and return value! -/
theorem typed_evalFn_simulates_hinted {name args before result after}
    (hplain : name.toList.head? ≠ some '$')
    (h : EvalFn W name args before result after) :
    EvalFn Fp32Hinted.W (renameFn name) args before result after := by
  revert hplain
  induction h using EvalFn.rec
    (motive_1 := fun ts ls e b v a _ =>
      noGlobalExpr e = true → EvalExpr Fp32Hinted.W ts ls (toHintedExpr e) b v a)
    (motive_2 := fun ts ls es b vs a _ =>
      noGlobalExprList es = true → EvalArgs Fp32Hinted.W ts ls (toHintedList es) b vs a)
    (motive_4 := fun ts ls e b tgt v a _ =>
      noGlobalExpr e = true → EvalExit Fp32Hinted.W ts ls (toHintedExpr e) b tgt v a)
    (motive_5 := fun ts ls es b tgt v a _ =>
      noGlobalExprList es = true → EvalArgsExit Fp32Hinted.W ts ls (toHintedList es) b tgt v a) with
  | block _ ih => rename_i hng; exact .block (ih (by simpa [noGlobalExpr] using hng))
  | blockExit _ ih => rename_i hng; exact .blockExit (ih (by simpa [noGlobalExpr] using hng))
  | literal => exact .literal
  | var hl => exact .var hl
  | global _ _ _ _ => rename_i hng; simp [noGlobalExpr] at hng
  | tuple _ ih => rename_i hng; exact .tuple (ih (by simpa [noGlobalExpr] using hng))
  | array _ ih => rename_i hng; exact .array (ih (by simpa [noGlobalExpr] using hng))
  | «repeat» _ ih => rename_i hng; exact .«repeat» (ih (by simpa [noGlobalExpr] using hng))
  | index _ hp ih => rename_i hng; exact .index (ih (by simpa [noGlobalExpr] using hng)) hp
  | slice _ hs ih => rename_i hng; exact .slice (ih (by simpa [noGlobalExpr] using hng)) hs
  | builtin _ ha ih => rename_i hng; exact .builtin (ih (by simpa [noGlobalExpr] using hng)) ha
  | update _ hu ih => rename_i hng; exact .update (ih (by simpa [noGlobalExpr] using hng)) hu
  | record _ ih => rename_i hng; exact .record (ih (by simpa [noGlobalExpr] using hng))
  | member _ hp ih => rename_i hng; exact .member (ih (by simpa [noGlobalExpr] using hng)) hp
  | construct _ ih => rename_i hng; exact .construct (ih (by simpa [noGlobalExpr] using hng))
  | constructAs _ ih => rename_i hng; exact .constructAs (ih (by simpa [noGlobalExpr] using hng))
  | project _ hp ih => rename_i hng; exact .project (ih (by simpa [noGlobalExpr] using hng)) hp
  | letValue _ hm _ ih1 ih2 =>
    rename_i hng
    simp only [noGlobalExpr, Bool.and_eq_true] at hng
    unfold World.matchPattern at hm
    rw [matchPattern_noGlobal_indep (c₂ := Fp32Hinted.W.constant) (d₂ := Fp32Hinted.W.constDepth) _ _ hng.1.1] at hm
    exact .letValue (ih1 hng.1.2) hm (ih2 hng.2)
  | store _ ih => rename_i hng; exact .store (ih (by simpa [noGlobalExpr] using hng))
  | load _ hl ih => rename_i hng; exact .load (ih (by simpa [noGlobalExpr] using hng)) hl
  | hint _ htyp ih =>
    rename_i hng
    rw [world_typed_eq] at htyp
    obtain ⟨_, hwrap⟩ := eval_wrapHintKey (ih (by simpa [noGlobalExpr] using hng))
    exact .hint hwrap htyp
  | neg _ hop ih => rename_i hng; exact .neg (ih (by simpa [noGlobalExpr] using hng)) hop
  | binary _ _ hop ih1 ih2 =>
    rename_i hng
    simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .binary (ih1 hng.1) (ih2 hng.2) hop
  | call _ _ ih1 ih2 =>
    rename_i hng
    simp only [noGlobalExpr, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hng
    obtain ⟨⟨hhead, hts⟩, hxs⟩ := hng
    refine .call (ih1 hxs) ?_
    simpa [instanceName, hts, List.isEmpty_nil, Generic.Instance.symbol] using
      ih2 (by simpa [instanceName, hts, Generic.Instance.symbol] using hhead)
  | matchValue _ hsel _ ih1 ih2 =>
    rename_i hng
    simp only [noGlobalExpr, Bool.and_eq_true] at hng
    obtain ⟨hngB, hsel'⟩ := selectArm_toHinted hng.2 hsel
    exact .matchValue (ih1 hng.1) hsel' (ih2 hngB)
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
    rename_i hng
    simp only [noGlobalExprList, Bool.and_eq_true] at hng
    exact .cons (ih1 hng.1) (ih2 hng.2)
  | intro hp _ ih =>
    intro hpl
    obtain ⟨hngB, hp'⟩ := prepare_toHinted hpl hp
    exact .intro hp' (ih hngB)
  | returned hp _ ih =>
    intro hpl
    obtain ⟨hngB, hp'⟩ := prepare_toHinted hpl hp
    exact .returned hp' (ih hngB)
  | exit _ ih => rename_i hng; exact .exit (ih (by simpa [noGlobalExpr] using hng))
  | exitPayload _ ih => rename_i hng; exact .exitPayload (ih (by simpa [noGlobalExpr] using hng))
  | fromBlock hne _ ih => rename_i hng; exact .fromBlock hne (ih (by simpa [noGlobalExpr] using hng))
  | fromGlobal _ _ _ _ => rename_i hng; simp [noGlobalExpr] at hng
  | fromTuple _ ih => rename_i hng; exact .fromTuple (ih (by simpa [noGlobalExpr] using hng))
  | fromArray _ ih => rename_i hng; exact .fromArray (ih (by simpa [noGlobalExpr] using hng))
  | fromRepeat _ ih => rename_i hng; exact .fromRepeat (ih (by simpa [noGlobalExpr] using hng))
  | fromIndex _ ih => rename_i hng; exact .fromIndex (ih (by simpa [noGlobalExpr] using hng))
  | fromSlice _ ih => rename_i hng; exact .fromSlice (ih (by simpa [noGlobalExpr] using hng))
  | fromBuiltin _ ih => rename_i hng; exact .fromBuiltin (ih (by simpa [noGlobalExpr] using hng))
  | fromUpdate _ ih => rename_i hng; exact .fromUpdate (ih (by simpa [noGlobalExpr] using hng))
  | fromRecord _ ih => rename_i hng; exact .fromRecord (ih (by simpa [noGlobalExpr] using hng))
  | fromMember _ ih => rename_i hng; exact .fromMember (ih (by simpa [noGlobalExpr] using hng))
  | fromConstruct _ ih => rename_i hng; exact .fromConstruct (ih (by simpa [noGlobalExpr] using hng))
  | fromConstructAs _ ih => rename_i hng; exact .fromConstructAs (ih (by simpa [noGlobalExpr] using hng))
  | fromProject _ ih => rename_i hng; exact .fromProject (ih (by simpa [noGlobalExpr] using hng))
  | fromLetValue _ ih =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .fromLetValue (ih hng.1.2)
  | letBody _ hm _ ih1 ih2 =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    unfold World.matchPattern at hm
    rw [matchPattern_noGlobal_indep (c₂ := Fp32Hinted.W.constant) (d₂ := Fp32Hinted.W.constDepth) _ _ hng.1.1] at hm
    exact .letBody (ih1 hng.1.2) hm (ih2 hng.2)
  | fromStore _ ih => rename_i hng; exact .fromStore (ih (by simpa [noGlobalExpr] using hng))
  | fromLoad _ ih => rename_i hng; exact .fromLoad (ih (by simpa [noGlobalExpr] using hng))
  | fromHint _ ih => rename_i hng; exact .fromHint (evalExit_wrapHintKey (ih (by simpa [noGlobalExpr] using hng)))
  | fromNeg _ ih => rename_i hng; exact .fromNeg (ih (by simpa [noGlobalExpr] using hng))
  | binaryLeft _ ih =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .binaryLeft (ih hng.1)
  | binaryRight _ _ ih1 ih2 =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .binaryRight (ih1 hng.1) (ih2 hng.2)
  | fromCall _ ih =>
    rename_i hng
    simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .fromCall (ih hng.2)
  | fromMatchValue _ ih =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    exact .fromMatchValue (ih hng.1)
  | matchBody _ hsel _ ih1 ih2 =>
    rename_i hng; simp only [noGlobalExpr, Bool.and_eq_true] at hng
    obtain ⟨hngB, hsel'⟩ := selectArm_toHinted hng.2 hsel
    exact .matchBody (ih1 hng.1) hsel' (ih2 hngB)
  | head _ ih =>
    rename_i hng; simp only [noGlobalExprList, Bool.and_eq_true] at hng
    exact .head (ih hng.1)
  | tail _ _ ih1 ih2 =>
    rename_i hng; simp only [noGlobalExprList, Bool.and_eq_true] at hng
    exact .tail (ih1 hng.1) (ih2 hng.2)

/-! ## Section 6: Headline AIR Soundness Theorems (Bit-Exact Equivalence to `Fp32Spec`) -/

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32TypedHints::fp32_mul` (typed `"fp.round.*"`). -/
theorem fp32TypedMulAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_mul", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32MulRneSpec a b := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, out, ha, hb, ho, rfl, rfl, hout, hEq, _⟩ :=
    Fp32Hinted.fp32_mul_eval_sound (typed_evalFn_simulates_hinted (by decide) hev)
  exact ⟨a, b, out, ha, hb, ho, rfl, rfl, Value.field.inj hEq, hout⟩

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32TypedHints::fp32_add` (typed `"fp.round.*"`). -/
theorem fp32TypedAddAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_add", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32AddRneSpec a b := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, out, ha, hb, ho, rfl, rfl, hout, hEq, _⟩ :=
    Fp32Hinted.fp32_add_eval_sound (typed_evalFn_simulates_hinted (by decide) hev)
  exact ⟨a, b, out, ha, hb, ho, rfl, rfl, Value.field.inj hEq, hout⟩

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32TypedHints::fp32_fma` (typed `"fp.round.*"`). -/
theorem fp32TypedFmaAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb xc outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_fma", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb, .field xc]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b c out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32FmaRneSpec a b c := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, c, out, ha, hb, hc, ho, rfl, rfl, rfl, hout, hEq, _⟩ :=
    Fp32Hinted.fp32_fma_eval_sound (typed_evalFn_simulates_hinted (by decide) hev)
  exact ⟨a, b, c, out, ha, hb, hc, ho, rfl, rfl, rfl, Value.field.inj hEq, hout⟩

/-- **Combined Headline Theorem (`fp32TypedHintsRne_sound`)**:
For any compiled Formal Aiur `Fp32TypedHints` artifact using the 10 fixed-arity
`"fp.round.*"` sub-channels, every accepting AIR trace for `fp32_mul`, `fp32_add`, and
`fp32_fma` is bit-for-bit equivalent to `Fp32Spec` (`fp32MulRneSpec`, `fp32AddRneSpec`,
`fp32FmaRneSpec`) across all finite non-NaN inputs, AND every hint site has a unique fixed
`(keyType, outputType)` signature per channel name (`typed_channels_fixed_arity`)! -/
theorem fp32TypedHintsRne_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    allHintSitesFixedArity = true ∧
    (∀ {rom xa xb outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_mul", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32MulRneSpec a b) ∧
    (∀ {rom xa xb outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_add", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32AddRneSpec a b) ∧
    (∀ {rom xa xb xc outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32TypedHints::fp32_fma", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb, .field xc]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b c out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32FmaRneSpec a b c) :=
  ⟨typed_channels_fixed_arity,
   fun h1 h2 h3 => fp32TypedMulAir_sound compiled h1 h2 h3,
   fun h1 h2 h3 => fp32TypedAddAir_sound compiled h1 h2 h3,
   fun h1 h2 h3 => fp32TypedFmaAir_sound compiled h1 h2 h3⟩

/-! ## Section 7: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Float.Fp32TypedHints.fp32TypedHintsRne_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp32TypedHintsRne_sound

/-- info: 'IxCCAiurZkml.Float.Fp32TypedHints.typed_channels_fixed_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_channels_fixed_arity

end IxCCAiurZkml.Float.Fp32TypedHints

