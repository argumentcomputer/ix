import IxCCAiurZkml.Common
import IxCCAiurZkml.Float.Fp32Spec
import Aiur.Library.U8
import Aiur.Library.Field

/-! # Opt-In Hinted IEEE-754 `FP32` RNE Round-Check AIR (`IxCCAiurZkml.Float.Fp32Hinted`)

Formal Aiur circuit (`module Fp32Hinted`) verifying IEEE-754-2019 binary32 round-to-nearest-
ties-to-even (`RNE`) `add`, `mul`, and single-rounding `fma` via the untrusted `"fp.round"`
hint channel using pure Goldilocks integer constraints and `UInt8`'s existing static tables
(zero new lookup tables!):
- Untrusted prover supplies `(rounded_bits, guard, round_bit, sticky_tail, ...)` via `"fp.round"`.
- Circuit enforces finite non-NaN inputs (`e < 255`), non-NaN output (`e = 255 → f = 0`),
  exact significand alignment, exact sticky-bit collapse, exact guard/round/sticky remainder
  decomposition, exact tie-to-even rounding, exact subnormal/normal carry-out, exact signed-zero
  rules, and exact overflow to `±Inf` / underflow to `±0`.
- Proves exact IEEE-754 RNE AIR soundness theorems (`fp32MulAir_sound`, `fp32AddAir_sound`,
  `fp32FmaAir_sound`, and combined headline `fp32HintedRne_sound`) directly from
  `Aiur.Optimized.GenericArtifact.check` against `Fp32Spec`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Float.Fp32Hinted

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml.Float.Fp32Spec

/-! ## Section 1: Formal Aiur Circuit (`module Fp32Hinted`, Hint Channel `"fp.round"`) -/

def dependencies : Modules.Program Nat :=
  Aiur.Library.U8.templates.append Aiur.Library.Field.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module Fp32Hinted {
  -- Range-check `0 <= x < 2^56` via 7 hinted little-endian bytes checked in `UInt8`.
  fn check_u56(x: Field) -> () {
    let b = hint::<[Field; 7]>("fp.round", (0, x));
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

  -- Check `0 <= q < 2^24` via 3 bytes and return exact `lsb = q % 2`.
  fn check_q_lsb(q: Field) -> Field {
    let b = hint::<[Field; 3]>("fp.round", (3, q));
    let b0_bits = UInt8::raw_bit_decomposition(b[0]);
    let (u1, u2) = UInt8::from_fields(b[1], b[2]);
    constrain_eq!(q, b[0] + 256 * UInt8::to_field(u1) + 65536 * UInt8::to_field(u2),
      "fp32 check_q_lsb recomposition");
    b0_bits[0]
  }

  -- Unpack a binary32 word `w` (`0 <= w < 2^32`) into `[s, e, f, M, E_shifted, is_zero, is_255]`.
  fn unpack_fp32(w: Field) -> [Field; 7] {
    let b = hint::<[Field; 4]>("fp.round", (1, w));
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

  -- Unified 1-limb RNE rounding verification for `x = (-1)^sr * n_val * 2^(e_off - 300)`
  -- (`1 <= n_val < 2^54`, `2 <= e_off <= 508`).
  fn check_rne_1limb(sr: Field, n_val: Field, e_off: Field, so: Field, eo: Field, fo: Field) -> () {
    constrain_eq!(so, sr, "fp32 nonzero result sign");
    let [mode, e_trunc, q, g, r_bit, s_tail, rem, tail] =
      hint::<[Field; 8]>("fp.round", (2, sr, n_val, e_off));
    let _ = match mode {
      0 => {
        check_rne_right(n_val, e_off, eo, fo, e_trunc, q, g, r_bit, s_tail, rem, tail);
        0
      },
      1 => {
        -- Exact left-shift (`1 <= lsh <= 23`)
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
        -- Deep underflow (`e_off <= 96`, i.e., `E <= -204`, `n_val * 2^E < 2^(-150)`)
        check_le_u56(e_off, 96);
        constrain_eq!(eo, 0, "fp32 underflow eo=0");
        constrain_eq!(fo, 0, "fp32 underflow fo=0");
        0
      },
      3 => {
        -- Huge overflow (`E >= 128`, i.e., `e_off >= 428`)
        check_le_u56(428, e_off);
        constrain_eq!(eo, 255, "fp32 overflow3 eo=255");
        constrain_eq!(fo, 0, "fp32 overflow3 fo=0");
        0
      },
      4 => {
        -- Overflow (`75 <= E <= 127` and `n_val >= 2^(128 - E)`)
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

  -- Helper: check `|a_val - b_val|` with sign selection for opposite-sign exact sum (both `< 2^54`).
  fn check_opp_sign_1limb(
    sa: Field, a_val: Field, sb: Field, b_val: Field,
    e_off: Field, neg_d: Field, so: Field, eo: Field, fo: Field
  ) -> () {
    let _ = match a_val - b_val {
      0 => {
        -- IEEE-754 RNE exact cancellation produces `+0.0`.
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

  -- Verify IEEE-754 binary32 RNE `out == add(a, b)` for finite non-NaN `a, b`.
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
            let [swap, far, neg_d] = hint::<[Field; 3]>("fp.round", (4, a, b));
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

  -- Verify IEEE-754 binary32 RNE single-rounding `out == fma(a, b, c)` for finite non-NaN `a, b, c`.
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
            let [fma_case, neg_d] = hint::<[Field; 2]>("fp.round", (5, a, b, c));
            let _ = match fma_case {
              0 => {
                -- Far-C (`Ec - Ep >= 52`): `|p| < (1/16) * ULP(c) => out == c`
                let d = ec_off - ep_off;
                check_le_u56(52, d);
                check_le_u56(d, 402);
                constrain_eq!(so, sc, "fp32 fma far-c sign");
                constrain_eq!(eo, ec, "fp32 fma far-c exp");
                constrain_eq!(fo, fc, "fp32 fma far-c frac");
                0
              },
              1 => {
                -- Mid-C sticky (`30 <= Ec - Ep <= 51`): collapse `p` at `eBase = Ec - 24`
                let d = ec_off - ep_off;
                check_le_u56(30, d);
                check_le_u56(d, 51);
                let k = d - 24;
                let pk = pow2_u6(k);
                let [p_hi, p_rem] = hint::<[Field; 2]>("fp.round", (6, mp, k));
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
                -- Exact 1-limb (`0 <= Ec - Ep <= 29`)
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
                -- Exact 1-limb (`1 <= Ep - Ec <= 5`)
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
                -- Mid-P sticky (`6 <= Ep - Ec <= 26`): collapse `c` at `eBase = Ep - 3`
                let d = ep_off - ec_off;
                check_le_u56(6, d);
                check_le_u56(d, 26);
                let k = d - 3;
                let pk = pow2_u6(k);
                let [c_hi, c_rem] = hint::<[Field; 2]>("fp.round", (6, mc, k));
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
                -- Far-P sticky (`Ep - Ec >= 27`): collapse `c` to sticky impulse `±1` at `Ep - 4`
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

  -- Compute-and-verify hinted `FP32` RNE `mul` (prover supplies `rounded_bits` on `"fp.round"`).
  fn fp32_mul(a: Field, b: Field) -> Field {
    let out = hint::<Field>("fp.round", (7, 0, a, b, 0));
    let _ = verify_fp32_mul(a, b, out);
    out
  }

  -- Compute-and-verify hinted `FP32` RNE `add` (prover supplies `rounded_bits` on `"fp.round"`).
  fn fp32_add(a: Field, b: Field) -> Field {
    let out = hint::<Field>("fp.round", (7, 1, a, b, 0));
    let _ = verify_fp32_add(a, b, out);
    out
  }

  -- Compute-and-verify hinted `FP32` RNE `fma` (prover supplies `rounded_bits` on `"fp.round"`).
  fn fp32_fma(a: Field, b: Field, c: Field) -> Field {
    let out = hint::<Field>("fp.round", (7, 2, a, b, c));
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
  "Fp32Hinted::verify_fp32_mul",
  "Fp32Hinted::verify_fp32_add",
  "Fp32Hinted::verify_fp32_fma",
  "Fp32Hinted::fp32_mul",
  "Fp32Hinted::fp32_add",
  "Fp32Hinted::fp32_fma"
]

/-! ## Section 2: Honest Prover Hint Dispatcher (`"fp.round"`) -/

private def bitLengthNat : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLengthNat ((n + 1) / 2)
termination_by n => n

private def computeRneWitness (nVal eOff : Nat) : List Nat :=
  let eInt : Int := (eOff : Int) - 300
  if eOff ≤ 96 then
    [2, 0, 0, 0, 0, 0, 0, 0]
  else if 428 ≤ eOff then
    [3, 0, 0, 0, 0, 0, 0, 0]
  else
    let bl := bitLengthNat nVal
    let msbExp : Int := (bl : Int) - 1 + eInt
    if 128 ≤ msbExp then
      [4, 0, 0, 0, 0, 0, 0, 0]
    else
      let eTrunc : Nat := if msbExp < -126 then 0 else (msbExp + 127).toNat
      let eTruncOff : Nat := eTrunc + (if eTrunc = 0 then 1 else 0) + 150
      if eOff ≤ eTruncOff then
        let sh := eTruncOff - eOff
        let p := 2 ^ sh
        let q := nVal / p
        let rem := nVal % p
        let (g, rBit, sTail, tail) :=
          if sh = 0 then (0, 0, 0, 0)
          else if sh = 1 then (rem, 0, 0, 0)
          else
            let quarter := p / 4
            let half := 2 * quarter
            let g := rem / half
            let rem1 := rem % half
            let rBit := rem1 / quarter
            let tail := rem1 % quarter
            let sTail := if tail = 0 then 0 else 1
            (g, rBit, sTail, tail)
        [0, eTrunc, q, g, rBit, sTail, rem, tail]
      else
        let lsh := eOff - eTruncOff
        let q := nVal * 2 ^ lsh
        [1, eTrunc, q, 0, 0, 0, 0, 0]

/-- Honest Lean `HintDispatcher F` implementing the `"fp.round"` channel for all
`Fp32Hinted` operations (`mul`, `add`, `fma`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "fp.round", .tuple [.field op, .field x] =>
      if op.val = 0 then
        .ok (.tuple ((List.range 7).map fun i => .field (((x.val / 256 ^ i) % 256 : Nat) : F)))
      else if op.val = 1 then
        .ok (.tuple ((List.range 4).map fun i => .field (((x.val / 256 ^ i) % 256 : Nat) : F)))
      else if op.val = 3 then
        .ok (.tuple ((List.range 3).map fun i => .field (((x.val / 256 ^ i) % 256 : Nat) : F)))
      else .error (.message "unknown fp.round 2-arg opcode")
    | "fp.round", .tuple [.field op, .field a, .field b] =>
      if op.val = 4 then
        let aw := UInt32.ofNat a.val
        let bw := UInt32.ofNat b.val
        let eaS := fp32ExpField aw + (if fp32ExpField aw = 0 then 1 else 0)
        let ebS := fp32ExpField bw + (if fp32ExpField bw = 0 then 1 else 0)
        let swap := if eaS < ebS then 1 else 0
        let (eHi, eLo, mHi, mLo) :=
          if swap = 0 then (eaS, ebS, fp32Sig aw, fp32Sig bw)
          else (ebS, eaS, fp32Sig bw, fp32Sig aw)
        let d := eHi - eLo
        let far := if 27 ≤ d then 1 else 0
        let negD := if far = 0 ∧ mHi * 2 ^ d < mLo then 1 else 0
        .ok (.tuple [.field (swap : F), .field (far : F), .field (negD : F)])
      else if op.val = 6 then
        let p := 2 ^ b.val
        .ok (.tuple [.field ((a.val / p : Nat) : F), .field ((a.val % p : Nat) : F)])
      else .error (.message "unknown fp.round 3-arg opcode")
    | "fp.round", .tuple [.field op, .field x1, .field x2, .field x3] =>
      if op.val = 2 then
        let ws := computeRneWitness x2.val x3.val
        .ok (.tuple (ws.map fun n => .field (n : F)))
      else if op.val = 5 then
        let aw := UInt32.ofNat x1.val
        let bw := UInt32.ofNat x2.val
        let cw := UInt32.ofNat x3.val
        let eaS := fp32ExpField aw + (if fp32ExpField aw = 0 then 1 else 0)
        let ebS := fp32ExpField bw + (if fp32ExpField bw = 0 then 1 else 0)
        let ecS := fp32ExpField cw + (if fp32ExpField cw = 0 then 1 else 0)
        let epOff := eaS + ebS
        let ecOff := ecS + 150
        let mp := fp32Sig aw * fp32Sig bw
        let mc := fp32Sig cw
        let (fCase, negD) :=
          if epOff + 52 ≤ ecOff then (0, 0)
          else if epOff + 30 ≤ ecOff then
            let k := ecOff - epOff - 24
            let pHi := mp / 2 ^ k
            let spSt := if mp % 2 ^ k = 0 then 0 else 1
            let aVal := 2 * (mc * 16777216)
            let bVal := 2 * pHi + spSt
            (1, if aVal < bVal then 1 else 0)
          else if epOff ≤ ecOff then
            let d := ecOff - epOff
            (2, if mc * 2 ^ d < mp then 1 else 0)
          else if epOff ≤ ecOff + 5 then
            let d := epOff - ecOff
            (3, if mp * 2 ^ d < mc then 1 else 0)
          else if epOff ≤ ecOff + 26 then (4, 0)
          else (5, 0)
        .ok (.tuple [.field (fCase : F), .field (negD : F)])
      else .error (.message "unknown fp.round 4-arg opcode")
    | "fp.round", .tuple [.field op, .field subOp, .field a, .field b, .field c] =>
      if op.val = 7 then
        let aw := UInt32.ofNat a.val
        let bw := UInt32.ofNat b.val
        let cw := UInt32.ofNat c.val
        let outW :=
          if subOp.val = 0 then fp32MulRneSpec aw bw
          else if subOp.val = 1 then fp32AddRneSpec aw bw
          else fp32FmaRneSpec aw bw cw
        .ok (.field (outW.toNat : F))
      else .error (.message "unknown fp.round 5-arg opcode")
    | _, _ => fallback channel key

/-! ## Section 3: Emit Prepared `Generic.Program F` & Local Evaluation Combinators -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Float.Fp32Hinted.Emitted program publicEntries true
end Emit

def source : Generic.Source F := ⟨Emitted.program, coreTables, tablesChecked⟩
abbrev W : SourceSemantics.World F := source.world

private def EvalTo (h : Heap F) (locals : Environment F Nat)
    (e : Generic.Expr F) (val : SourceValue F) : Prop :=
  ∀ r h', EvalExpr W [] locals e h r h' → r = val ∧ h' = h

private def EvalArgsTo (h : Heap F) (locals : Environment F Nat)
    (es : List (Generic.Expr F)) (vals : List (SourceValue F)) : Prop :=
  ∀ rs h', EvalArgs W [] locals es h rs h' → rs = vals ∧ h' = h

private theorem evalTo_lit {h locals} (c : F) : EvalTo h locals (.literal c) (.field c) :=
  fun _ _ ev => ev.literal_inv

private theorem evalTo_var {h locals n v} (hn : locals.find? (·.1 == n) = some (n, v)) :
    EvalTo h locals (.var n) v := by
  intro r h' ev; obtain ⟨hl, rfl⟩ := ev.var_inv; rw [hn] at hl; cases hl; exact ⟨rfl, rfl⟩

private theorem evalTo_index {h locals e xs i v}
    (he : EvalTo h locals e (.tuple xs)) (hi : xs[i]? = some v) :
    EvalTo h locals (.index e i) v := by
  intro r h' ev; obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := he inp h' hv
  simp only [projectValue, hi, pure, Except.pure, Except.ok.injEq] at hp
  exact ⟨hp.symm, rfl⟩

private theorem evalArgsTo_nil {h locals} : EvalArgsTo h locals [] [] :=
  fun _ _ ev => ev.nil_inv

private theorem evalArgsTo_cons {h locals e es v vs}
    (he : EvalTo h locals e v) (hes : EvalArgsTo h locals es vs) :
    EvalArgsTo h locals (e :: es) (v :: vs) := by
  intro rs h' ev; obtain ⟨x, xs, m, rfl, hx, hxs⟩ := ev.cons_inv
  obtain ⟨rfl, hm⟩ := he x m hx; subst m
  obtain ⟨rfl, rfl⟩ := hes xs h' hxs; exact ⟨rfl, rfl⟩

private theorem evalTo_tuple {h locals es vs} (hes : EvalArgsTo h locals es vs) :
    EvalTo h locals (.tuple es) (.tuple vs) := by
  intro r h' ev; obtain ⟨rs, hA, rfl⟩ := ev.tuple_inv
  obtain ⟨rfl, rfl⟩ := hes rs h' hA; exact ⟨rfl, rfl⟩

private theorem evalTo_array {h locals es vs} (hes : EvalArgsTo h locals es vs) :
    EvalTo h locals (.array es) (.tuple vs) := by
  intro r h' ev; obtain ⟨rs, hA, rfl⟩ := ev.array_inv
  obtain ⟨rfl, rfl⟩ := hes rs h' hA; exact ⟨rfl, rfl⟩

private theorem evalTo_call {h locals name es vs out}
    (hes : EvalArgsTo h locals es vs)
    (hfn : ∀ r h', EvalFn W name vs h r h' → r = out ∧ h' = h) :
    EvalTo h locals (.call name (some []) es) out := by
  intro r h' ev; obtain ⟨rs, m, hA, hC⟩ := ev.call_inv
  obtain ⟨rfl, hm⟩ := hes rs m hA; subst m
  simp only [instanceName_plain_some] at hC; exact hfn r h' hC

private theorem evalTo_add {h locals e1 e2 a b}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .add e1 e2) (.field (a + b)) := computes_add ha hb

private theorem evalTo_sub {h locals e1 e2 a b}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .sub e1 e2) (.field (a - b)) := computes_sub ha hb

private theorem evalTo_mul {h locals e1 e2 a b}
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .mul e1 e2) (.field (a * b)) := computes_mul ha hb

private theorem evalTo_div {h locals e1 e2 a b} (hb0 : b ≠ 0)
    (ha : EvalTo h locals e1 (.field a)) (hb : EvalTo h locals e2 (.field b)) :
    EvalTo h locals (.binary .div e1 e2) (.field (a / b)) := computes_div hb0 ha hb

private theorem step_let_bind {h locals nm e rest v r h'}
    (he : EvalTo h locals e v)
    (ev : EvalExpr W [] locals (.letValue (.bind nm) e rest) h r h') :
    EvalExpr W [] ((nm, v) :: locals) rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := he inp m hE; subst m
  rw [matchPattern_bind] at hM; cases hM; exact body

private theorem step_let_wild {h locals e rest v r h'}
    (he : EvalTo h locals e v)
    (ev : EvalExpr W [] locals (.letValue .wildcard e rest) h r h') :
    EvalExpr W [] locals rest h r h' := by
  obtain ⟨inp, m, bs, hE, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := he inp m hE; subst m
  rw [matchPattern_wildcard] at hM; cases hM; exact body

private theorem step_assertEq {h locals a lhs rhs rest x y r h'}
    (hl : EvalTo h locals lhs (.field x)) (hr : EvalTo h locals rhs (.field y))
    (ev : EvalExpr W [] locals (.letValue .wildcard (.builtin (.assertEq a) [lhs, rhs]) rest) h r h') :
    x = y ∧ EvalExpr W [] locals rest h r h' := by
  obtain ⟨_, m, bs, hChk, hM, body⟩ := ev.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
  obtain ⟨rfl, hmL⟩ := hl vx mL hL; subst mL
  obtain ⟨rfl, hm⟩ := hr vy m hR; subst m
  rw [matchPattern_wildcard] at hM; cases hM
  exact ⟨Value.field.inj hEq, body⟩

/-! ## Section 4: Lookup & Primitive `EvalFn` Soundness Lemmas -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem fromFieldMap_not_fn : Emitted.program.sourceFunction? "UInt8::from_field" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem rawBitDecomp_not_fn : Emitted.program.sourceFunction? "UInt8::raw_bit_decomposition" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem rangePair_not_fn : Emitted.program.sourceFunction? "UInt8::range_pair" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_u8_to_field :
    Emitted.program.sourceFunction? "UInt8::to_field" =
      some { types := [], params := Emitted.UInt8.to_field.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.to_field.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.to_field) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_from_fields :
    Emitted.program.sourceFunction? "UInt8::from_fields" =
      some { types := [], params := Emitted.UInt8.from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_is_zero :
    Emitted.program.sourceFunction? "Fields::is_zero" =
      some { types := [], params := Emitted.Fields.is_zero.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fields.is_zero.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fields.is_zero) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u56 :
    Emitted.program.sourceFunction? "Fp32Hinted::check_u56" =
      some { types := [], params := Emitted.Fp32Hinted.check_u56.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_u56.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_u56) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_lt_u56 :
    Emitted.program.sourceFunction? "Fp32Hinted::check_lt_u56" =
      some { types := [], params := Emitted.Fp32Hinted.check_lt_u56.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_lt_u56.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_lt_u56) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_le_u56 :
    Emitted.program.sourceFunction? "Fp32Hinted::check_le_u56" =
      some { types := [], params := Emitted.Fp32Hinted.check_le_u56.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_le_u56.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_le_u56) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_pow2_u6 :
    Emitted.program.sourceFunction? "Fp32Hinted::pow2_u6" =
      some { types := [], params := Emitted.Fp32Hinted.pow2_u6.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.pow2_u6.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.pow2_u6) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_q_lsb :
    Emitted.program.sourceFunction? "Fp32Hinted::check_q_lsb" =
      some { types := [], params := Emitted.Fp32Hinted.check_q_lsb.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_q_lsb.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_q_lsb) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_unpack_fp32 :
    Emitted.program.sourceFunction? "Fp32Hinted::unpack_fp32" =
      some { types := [], params := Emitted.Fp32Hinted.unpack_fp32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.unpack_fp32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.unpack_fp32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_rne_right :
    Emitted.program.sourceFunction? "Fp32Hinted::check_rne_right" =
      some { types := [], params := Emitted.Fp32Hinted.check_rne_right.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_rne_right.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_rne_right) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_rne_1limb :
    Emitted.program.sourceFunction? "Fp32Hinted::check_rne_1limb" =
      some { types := [], params := Emitted.Fp32Hinted.check_rne_1limb.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_rne_1limb.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_rne_1limb) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_opp_sign_1limb :
    Emitted.program.sourceFunction? "Fp32Hinted::check_opp_sign_1limb" =
      some { types := [], params := Emitted.Fp32Hinted.check_opp_sign_1limb.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.check_opp_sign_1limb.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.check_opp_sign_1limb) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_fp32_mul :
    Emitted.program.sourceFunction? "Fp32Hinted::verify_fp32_mul" =
      some { types := [], params := Emitted.Fp32Hinted.verify_fp32_mul.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.verify_fp32_mul.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.verify_fp32_mul) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_fp32_add :
    Emitted.program.sourceFunction? "Fp32Hinted::verify_fp32_add" =
      some { types := [], params := Emitted.Fp32Hinted.verify_fp32_add.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.verify_fp32_add.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.verify_fp32_add) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_fp32_fma :
    Emitted.program.sourceFunction? "Fp32Hinted::verify_fp32_fma" =
      some { types := [], params := Emitted.Fp32Hinted.verify_fp32_fma.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.verify_fp32_fma.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.verify_fp32_fma) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_fp32_mul :
    Emitted.program.sourceFunction? "Fp32Hinted::fp32_mul" =
      some { types := [], params := Emitted.Fp32Hinted.fp32_mul.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.fp32_mul.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.fp32_mul) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_fp32_add :
    Emitted.program.sourceFunction? "Fp32Hinted::fp32_add" =
      some { types := [], params := Emitted.Fp32Hinted.fp32_add.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.fp32_add.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.fp32_add) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_fp32_fma :
    Emitted.program.sourceFunction? "Fp32Hinted::fp32_fma" =
      some { types := [], params := Emitted.Fp32Hinted.fp32_fma.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Fp32Hinted.fp32_fma.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Fp32Hinted.fp32_fma) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem u8_to_field_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [.field x] h r h') : r = .field x ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_to_field (by decide +kernel) ev
  dsimp only [Emitted.UInt8.to_field] at body
  exact evalTo_var (n := "byte") rfl r h' body

private theorem u8_from_field_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_field" [.field x] h r h') :
    ∃ n : Nat, n < 256 ∧ x = (n : F) ∧ r = .field (n : F) ∧ h' = h := by
  obtain ⟨row, hLook, hVal, rfl⟩ := evalFn_map_lookup_inv fromFieldMap_not_fn ev
  obtain ⟨a, ha, hx, hRow⟩ := lookup_fromField_inv hLook
  exact ⟨a, ha, Value.field.inj hx, by rw [hVal, hRow], rfl⟩

private theorem u8_from_fields_eval_sound {xa xb : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_fields" [.field xa, .field xb] h r h') :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ xa = (a : F) ∧ xb = (b : F) ∧
      r = .tuple [.field (a : F), .field (b : F)] ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_from_fields (by decide +kernel) ev
  dsimp only [Emitted.UInt8.from_fields] at body
  obtain ⟨_, m, bs, hC, hM, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨rfl, hm'⟩ := (evalArgsTo_cons (evalTo_var (n := "a") rfl)
    (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)) vs m' hA
  subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨row, hLook, _, hm⟩ := evalFn_map_lookup_inv rangePair_not_fn hF
  subst m
  obtain ⟨an, bn, ha256, hb256, hxa, hxb, _⟩ := lookup_rangePair_inv hLook
  have hxaF := Value.field.inj hxa; have hxbF := Value.field.inj hxb
  rw [matchPattern_wildcard] at hM; cases hM
  obtain ⟨rfl, rfl⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_var (n := "a") rfl)
    (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil))) r h' body
  exact ⟨an, bn, ha256, hb256, hxaF, hxbF, by rw [hxaF, hxbF], rfl⟩

private theorem is_zero_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field x] h r h') :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  have body := EvalFn.function_inv find_is_zero (by decide +kernel) ev
  dsimp only [Emitted.Fields.is_zero] at body
  obtain ⟨inp, mM, bsM, brM, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp body
  obtain ⟨rfl, hmM⟩ := evalTo_var (n := "x") rfl inp mM hScrut; subst mM
  by_cases hz : x = 0
  · subst hz
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
      Option.some.injEq, Prod.mk.injEq] at hSel
    rcases hSel with ⟨rfl, rfl⟩
    simpa using evalTo_lit 1 r h' hBr
  · have hne : ¬ ((0 : F) = x) := Ne.symm hz
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      hne, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
      Option.some.injEq, Prod.mk.injEq] at hSel
    rcases hSel with ⟨rfl, rfl⟩
    simpa [hz] using evalTo_lit 0 r h' hBr

private theorem check_u56_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::check_u56" [.field x] h r h') :
    ∃ n : Nat, n < 2 ^ 56 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u56 (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_u56] at body
  obtain ⟨bV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, bC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 0)
    (evalArgsTo_cons (evalTo_var (n := "x") rfl) evalArgsTo_nil))) keyV m0 hKey
  subst m0
  obtain ⟨bs, hlen7, hbVal⟩ := constant_typed_field_tuple (n := 7)
    (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rcases bs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen7
  rw [hbVal, matchPattern_bind] at hM0; cases hM0
  have stepP : ∀ {locs : Environment F Nat} {n0 n1 : String} {i0 i1 : Nat} {v0 v1 : F}
      {rest : Generic.Expr F} {res : SourceValue F} {hr : Heap F},
      locs.find? (·.1 == "b") = some ("b", .tuple [.field x0, .field x1, .field x2, .field x3,
        .field x4, .field x5, .field x6]) →
      ([Value.field x0, .field x1, .field x2, .field x3, .field x4, .field x5, .field x6] :
        List (SourceValue F))[i0]? = some (.field v0) →
      ([Value.field x0, .field x1, .field x2, .field x3, .field x4, .field x5, .field x6] :
        List (SourceValue F))[i1]? = some (.field v1) →
      EvalExpr W [] locs (.letValue (.tuple [.bind n0, .bind n1])
        (.call "UInt8::from_fields" (some []) [.index (.var "b") i0, .index (.var "b") i1]) rest) h res hr →
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v0 = (a : F) ∧ v1 = (b : F) ∧
        EvalExpr W [] ((n0, .field (a : F)) :: (n1, .field (b : F)) :: locs) rest h res hr := by
    intro locs n0 n1 i0 i1 v0 v1 rest res hr hb hi0 hi1 ev'
    obtain ⟨inp, m, bs', hC, hM, bdy⟩ := ev'.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨hvs, hm'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var hb) hi0)
      (evalArgsTo_cons (evalTo_index (evalTo_var hb) hi1) evalArgsTo_nil)) vs m' hA
    rw [hvs] at hF; subst m'
    simp only [instanceName_plain_some] at hF
    obtain ⟨a, b, ha, hb', hv0, hv1, rfl, hm⟩ := u8_from_fields_eval_sound hF
    subst m
    have hpat : W.matchPattern [] h (.tuple [.bind n0, .bind n1]) (.tuple [.field (a : F), .field (b : F)]) =
        .ok (some [(n0, .field (a : F)), (n1, .field (b : F))]) := by
      simp [World.matchPattern, matchPatternWith, matchListWith]
    rw [hpat] at hM; cases hM
    exact ⟨a, b, ha, hb', hv0, hv1, bdy⟩
  obtain ⟨b0, b1, h0, h1, _, _, body⟩ := stepP rfl rfl rfl body
  obtain ⟨b2, b3, h2, h3, _, _, body⟩ := stepP rfl rfl rfl body
  obtain ⟨b4, b5, h4, h5, _, _, body⟩ := stepP rfl rfl rfl body
  obtain ⟨u6V, m6, bs6, hC6, hM6, body⟩ := body.letValue_inv
  obtain ⟨vs6, m6', hA6, hF6⟩ := hC6.call_inv
  obtain ⟨rfl, hm6'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil) vs6 m6' hA6
  subst m6'; simp only [instanceName_plain_some] at hF6
  obtain ⟨b6, h6, _, rfl, hm6⟩ := u8_from_field_eval_sound hF6
  subst m6; rw [matchPattern_bind] at hM6; cases hM6
  have hto := fun (nm : String) (v : F) {ls : Environment F Nat}
      (hn : ls.find? (·.1 == nm) = some (nm, .field v)) =>
    evalTo_call (h := h) (locals := ls) (evalArgsTo_cons (evalTo_var hn) evalArgsTo_nil)
      (fun _ _ e => u8_to_field_eval_sound e)
  obtain ⟨hEq, body⟩ := step_assertEq (evalTo_var (n := "x") rfl)
    (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add (evalTo_add
      (hto "u0" _ rfl)
      (evalTo_mul (evalTo_lit 256) (hto "u1" _ rfl)))
      (evalTo_mul (evalTo_lit 65536) (hto "u2" _ rfl)))
      (evalTo_mul (evalTo_lit 16777216) (hto "u3" _ rfl)))
      (evalTo_mul (evalTo_lit 4294967296) (hto "u4" _ rfl)))
      (evalTo_mul (evalTo_lit 1099511627776) (hto "u5" _ rfl)))
      (evalTo_mul (evalTo_lit 281474976710656) (hto "u6" _ rfl))) body
  obtain ⟨rfl, rfl⟩ := (evalTo_tuple evalArgsTo_nil) r h' body
  set n : Nat := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 +
    1099511627776 * b5 + 281474976710656 * b6
  refine ⟨n, by omega, ?_, rfl, rfl⟩
  rw [hEq]; push_cast [n]; ring

private theorem check_lt_u56_eval_sound {xn yn : Nat} (hx : xn < 2 ^ 56) (hy : yn ≤ 2 ^ 56)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::check_lt_u56" [.field (xn : F), .field (yn : F)] h r h') :
    xn < yn ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_lt_u56 (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_lt_u56] at body
  obtain ⟨vs, m, hA, hF⟩ := body.call_inv
  obtain ⟨rfl, hm⟩ := (evalArgsTo_cons
    (evalTo_sub (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_lit 1)) (evalTo_var (n := "x") rfl))
    evalArgsTo_nil) vs m hA
  subst m; simp only [instanceName_plain_some] at hF
  obtain ⟨d, hd, hEq, rfl, rfl⟩ := check_u56_eval_sound hF
  have hf : ((xn + 1 + d : Nat) : F) = (yn : F) := by push_cast; linear_combination -hEq
  have hmod := modulus_eq
  have hn := natCast_inj (by omega) (by omega) hf
  exact ⟨by omega, rfl, rfl⟩

private theorem check_le_u56_eval_sound {xn yn : Nat} (hx : xn ≤ 2 ^ 56) (hy : yn ≤ 2 ^ 56)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::check_le_u56" [.field (xn : F), .field (yn : F)] h r h') :
    xn ≤ yn ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_le_u56 (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_le_u56] at body
  obtain ⟨vs, m, hA, hF⟩ := body.call_inv
  obtain ⟨rfl, hm⟩ := (evalArgsTo_cons
    (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl))
    evalArgsTo_nil) vs m hA
  subst m; simp only [instanceName_plain_some] at hF
  obtain ⟨d, hd, hEq, rfl, rfl⟩ := check_u56_eval_sound hF
  have hf : ((xn + d : Nat) : F) = (yn : F) := by push_cast; linear_combination -hEq
  have hmod := modulus_eq
  have hn := natCast_inj (by omega) (by omega) hf
  exact ⟨by omega, rfl, rfl⟩

private theorem pow2_u6_eval_sound {k : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::pow2_u6" [.field k] h r h') :
    ∃ kn : Nat, kn < 64 ∧ k = (kn : F) ∧ r = .field ((2 ^ kn : Nat) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_pow2_u6 (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.pow2_u6] at body
  obtain ⟨bV, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ := (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'; simp only [instanceName_plain_some] at hF0
  obtain ⟨row, hLook, hVal, hm0⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF0
  subst m0
  obtain ⟨kn, hkn256, hkEq, hBits⟩ := lookup_rawBitDecomp_inv hLook
  have hkF : k = (kn : F) := Value.field.inj hkEq
  rw [hVal, hBits, matchPattern_bind] at hM0; cases hM0
  set bF : Nat → F := fun i => (((kn / 2 ^ i) % 2 : Nat) : F)
  have hR8 : (List.range 8).map (fun i => (Value.field (((kn / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
      [.field (bF 0), .field (bF 1), .field (bF 2), .field (bF 3),
       .field (bF 4), .field (bF 5), .field (bF 6), .field (bF 7)] := rfl
  rw [hR8] at body
  obtain ⟨hb6, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "bits") rfl) rfl) (evalTo_lit 0) body
  obtain ⟨hb7, body⟩ := step_assertEq (evalTo_index (evalTo_var (n := "bits") rfl) rfl) (evalTo_lit 0) body
  have hmod := modulus_eq
  have h6 : kn / 64 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [bF] using hb6)
  have h7 : kn / 128 % 2 = 0 := natCast_inj (by omega) (by decide) (by simpa [bF] using hb7)
  have hkn64 : kn < 64 := by omega
  have body := step_let_bind (nm := "p01")
    (evalTo_mul (evalTo_add (evalTo_lit 1) (evalTo_index (evalTo_var (n := "bits") rfl) rfl))
      (evalTo_add (evalTo_lit 1) (evalTo_mul (evalTo_lit 3) (evalTo_index (evalTo_var (n := "bits") rfl) rfl)))) body
  have body := step_let_bind (nm := "p23")
    (evalTo_mul (evalTo_add (evalTo_lit 1) (evalTo_mul (evalTo_lit 15) (evalTo_index (evalTo_var (n := "bits") rfl) rfl)))
      (evalTo_add (evalTo_lit 1) (evalTo_mul (evalTo_lit 255) (evalTo_index (evalTo_var (n := "bits") rfl) rfl)))) body
  have body := step_let_bind (nm := "p45")
    (evalTo_mul (evalTo_add (evalTo_lit 1) (evalTo_mul (evalTo_lit 65535) (evalTo_index (evalTo_var (n := "bits") rfl) rfl)))
      (evalTo_add (evalTo_lit 1) (evalTo_mul (evalTo_lit 4294967295) (evalTo_index (evalTo_var (n := "bits") rfl) rfl)))) body
  obtain ⟨rfl, rfl⟩ := (evalTo_mul (evalTo_mul (evalTo_var (n := "p01") rfl) (evalTo_var (n := "p23") rfl))
    (evalTo_var (n := "p45") rfl)) r h' body
  refine ⟨kn, hkn64, hkF, ?_, rfl⟩
  congr 1
  -- Factor `kn = k01 + 4 * k23 + 16 * k45` with each in `0..3` (12 tiny checks!)
  set k01 := kn % 4; set k23 := (kn / 4) % 4; set k45 := kn / 16
  have hkn_split : kn = k01 + 4 * k23 + 16 * k45 := by omega
  have h01 : (1 + bF 0) * (1 + 3 * bF 1) = ((2 ^ k01 : Nat) : F) := by
    have hb0 : kn / 2 ^ 0 % 2 = k01 % 2 := by omega
    have hb1 : kn / 2 ^ 1 % 2 = k01 / 2 % 2 := by omega
    simp only [bF, hb0, hb1]
    have : k01 < 4 := by omega
    interval_cases k01 <;> norm_num
  have h23 : (1 + 15 * bF 2) * (1 + 255 * bF 3) = ((2 ^ (4 * k23) : Nat) : F) := by
    have hb2 : kn / 2 ^ 2 % 2 = k23 % 2 := by omega
    have hb3 : kn / 2 ^ 3 % 2 = k23 / 2 % 2 := by omega
    simp only [bF, hb2, hb3]
    have : k23 < 4 := by omega
    interval_cases k23 <;> norm_num
  have h45 : (1 + 65535 * bF 4) * (1 + 4294967295 * bF 5) = ((2 ^ (16 * k45) : Nat) : F) := by
    have hb4 : kn / 2 ^ 4 % 2 = k45 % 2 := by omega
    have hb5 : kn / 2 ^ 5 % 2 = k45 / 2 % 2 := by omega
    simp only [bF, hb4, hb5]
    have : k45 < 4 := by omega
    interval_cases k45 <;> norm_num
  rw [h01, h23, h45, hkn_split, Nat.pow_add, Nat.pow_add]
  push_cast; ring

private theorem check_q_lsb_eval_sound {q : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::check_q_lsb" [.field q] h r h') :
    ∃ qn : Nat, qn < 2 ^ 24 ∧ q = (qn : F) ∧ r = .field ((qn % 2 : Nat) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_check_q_lsb (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_q_lsb] at body
  obtain ⟨bV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, bC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 3)
    (evalArgsTo_cons (evalTo_var (n := "q") rfl) evalArgsTo_nil))) keyV m0 hKey
  subst m0
  obtain ⟨bs, hlen3, hbVal⟩ := constant_typed_field_tuple (n := 3)
    (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rcases bs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  all_goals simp at hlen3
  rw [hbVal, matchPattern_bind] at hM0; cases hM0
  obtain ⟨bitsV, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨row, hLook, hVal, hm1⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF1
  subst m1
  obtain ⟨b0, hb0, hx0, hBits⟩ := lookup_rawBitDecomp_inv hLook
  have hx0F : x0 = (b0 : F) := Value.field.inj hx0
  rw [hVal, hBits, matchPattern_bind] at hM1; cases hM1
  obtain ⟨pV, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨rfl, hm2'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl)
    (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil)) vs2 m2' hA2
  subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨b1, b2, hb1, hb2, hx1, hx2, rfl, hm2⟩ := u8_from_fields_eval_sound hF2
  subst m2
  have hpat : W.matchPattern [] h (.tuple [.bind "u1", .bind "u2"]) (.tuple [.field (b1 : F), .field (b2 : F)]) =
      .ok (some [("u1", .field (b1 : F)), ("u2", .field (b2 : F))]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM2; cases hM2
  obtain ⟨hqEq, body⟩ := step_assertEq (evalTo_var (n := "q") rfl)
    (evalTo_add (evalTo_add (evalTo_index (evalTo_var (n := "b") rfl) rfl)
      (evalTo_mul (evalTo_lit 256) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u1") rfl) evalArgsTo_nil)
        (fun _ _ e => u8_to_field_eval_sound e))))
      (evalTo_mul (evalTo_lit 65536) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u2") rfl) evalArgsTo_nil)
        (fun _ _ e => u8_to_field_eval_sound e)))) body
  obtain ⟨rfl, rfl⟩ := evalTo_index (evalTo_var (n := "b0_bits") rfl) rfl r h' body
  set qn : Nat := b0 + 256 * b1 + 65536 * b2
  refine ⟨qn, by omega, ?_, ?_, rfl⟩
  · rw [hqEq, hx0F]; push_cast [qn]; ring
  · simp [qn, show (b0 + 256 * b1 + 65536 * b2) % 2 = b0 % 2 by omega]

private theorem byte_bit_prod_eq_255 (n : Nat) (hn : n < 256) :
    ((((n % 2 : Nat) : F) * ((n / 2 % 2 : Nat) : F)) *
      (((n / 4 % 2 : Nat) : F) * ((n / 8 % 2 : Nat) : F))) *
    ((((n / 16 % 2 : Nat) : F) * ((n / 32 % 2 : Nat) : F)) *
      (((n / 64 % 2 : Nat) : F) * ((n / 128 % 2 : Nat) : F))) =
    if n = 255 then (1 : F) else 0 := by
  by_cases h255 : n = 255
  · subst h255; norm_num
  · rw [ite_false_of h255]
    have h0 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
    have h1 : n / 2 = n / 2 % 2 + 2 * (n / 4) := by rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 2) 2).symm
    have h2 : n / 4 = n / 4 % 2 + 2 * (n / 8) := by rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 4) 2).symm
    have h3 : n / 8 = n / 8 % 2 + 2 * (n / 16) := by rw [show (16 : Nat) = 8 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 8) 2).symm
    have h4 : n / 16 = n / 16 % 2 + 2 * (n / 32) := by rw [show (32 : Nat) = 16 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 16) 2).symm
    have h5 : n / 32 = n / 32 % 2 + 2 * (n / 64) := by rw [show (64 : Nat) = 32 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 32) 2).symm
    have h6 : n / 64 = n / 64 % 2 + 2 * (n / 128) := by rw [show (128 : Nat) = 64 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 64) 2).symm
    have h7 : n / 128 = n / 128 % 2 := (Nat.mod_eq_of_lt (by omega)).symm
    by_cases c0 : n % 2 = 0; · rw [c0, Nat.cast_zero]; ring
    by_cases c1 : n / 2 % 2 = 0; · rw [c1, Nat.cast_zero]; ring
    by_cases c2 : n / 4 % 2 = 0; · rw [c2, Nat.cast_zero]; ring
    by_cases c3 : n / 8 % 2 = 0; · rw [c3, Nat.cast_zero]; ring
    by_cases c4 : n / 16 % 2 = 0; · rw [c4, Nat.cast_zero]; ring
    by_cases c5 : n / 32 % 2 = 0; · rw [c5, Nat.cast_zero]; ring
    by_cases c6 : n / 64 % 2 = 0; · rw [c6, Nat.cast_zero]; ring
    by_cases c7 : n / 128 % 2 = 0; · rw [c7, Nat.cast_zero]; ring
    have : n % 2 = 1 ∧ n / 2 % 2 = 1 ∧ n / 4 % 2 = 1 ∧ n / 8 % 2 = 1 ∧
        n / 16 % 2 = 1 ∧ n / 32 % 2 = 1 ∧ n / 64 % 2 = 1 ∧ n / 128 % 2 = 1 :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    omega

private theorem byte_bit_prod_eq_0 (n : Nat) (hn : n < 256) :
    (((1 - ((n % 2 : Nat) : F)) * (1 - ((n / 2 % 2 : Nat) : F))) *
      ((1 - ((n / 4 % 2 : Nat) : F)) * (1 - ((n / 8 % 2 : Nat) : F)))) *
    (((1 - ((n / 16 % 2 : Nat) : F)) * (1 - ((n / 32 % 2 : Nat) : F))) *
      ((1 - ((n / 64 % 2 : Nat) : F)) * (1 - ((n / 128 % 2 : Nat) : F)))) =
    if n = 0 then (1 : F) else 0 := by
  by_cases h0n : n = 0
  · subst h0n; norm_num
  · rw [ite_false_of h0n]
    have h0 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
    have h1 : n / 2 = n / 2 % 2 + 2 * (n / 4) := by rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 2) 2).symm
    have h2 : n / 4 = n / 4 % 2 + 2 * (n / 8) := by rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 4) 2).symm
    have h3 : n / 8 = n / 8 % 2 + 2 * (n / 16) := by rw [show (16 : Nat) = 8 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 8) 2).symm
    have h4 : n / 16 = n / 16 % 2 + 2 * (n / 32) := by rw [show (32 : Nat) = 16 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 16) 2).symm
    have h5 : n / 32 = n / 32 % 2 + 2 * (n / 64) := by rw [show (64 : Nat) = 32 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 32) 2).symm
    have h6 : n / 64 = n / 64 % 2 + 2 * (n / 128) := by rw [show (128 : Nat) = 64 * 2 from rfl, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div (n / 64) 2).symm
    have h7 : n / 128 = n / 128 % 2 := (Nat.mod_eq_of_lt (by omega)).symm
    by_cases c0 : n % 2 = 1; · rw [c0, Nat.cast_one]; ring
    by_cases c1 : n / 2 % 2 = 1; · rw [c1, Nat.cast_one]; ring
    by_cases c2 : n / 4 % 2 = 1; · rw [c2, Nat.cast_one]; ring
    by_cases c3 : n / 8 % 2 = 1; · rw [c3, Nat.cast_one]; ring
    by_cases c4 : n / 16 % 2 = 1; · rw [c4, Nat.cast_one]; ring
    by_cases c5 : n / 32 % 2 = 1; · rw [c5, Nat.cast_one]; ring
    by_cases c6 : n / 64 % 2 = 1; · rw [c6, Nat.cast_one]; ring
    by_cases c7 : n / 128 % 2 = 1; · rw [c7, Nat.cast_one]; ring
    have : n % 2 = 0 ∧ n / 2 % 2 = 0 ∧ n / 4 % 2 = 0 ∧ n / 8 % 2 = 0 ∧
        n / 16 % 2 = 0 ∧ n / 32 % 2 = 0 ∧ n / 64 % 2 = 0 ∧ n / 128 % 2 = 0 :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    omega

set_option maxHeartbeats 400000 in
/-- Exact `EvalFn` soundness of `Fp32Hinted::unpack_fp32`. -/
theorem unpack_fp32_eval_sound {w : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::unpack_fp32" [.field w] h r h') :
    ∃ w32 : UInt32, w = (w32.toNat : F) ∧
      r = .tuple [
        .field (fp32Sign w32 : F),
        .field (fp32ExpField w32 : F),
        .field (fp32Frac w32 : F),
        .field (fp32Sig w32 : F),
        .field ((fp32ExpField w32 + if fp32ExpField w32 = 0 then 1 else 0 : Nat) : F),
        .field (if isZero32 w32 then 1 else 0),
        .field (if fp32ExpField w32 = 255 then 1 else 0)] ∧ h' = h := by
  have body := EvalFn.function_inv find_unpack_fp32 (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.unpack_fp32] at body
  obtain ⟨bV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, bC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 1)
    (evalArgsTo_cons (evalTo_var (n := "w") rfl) evalArgsTo_nil))) keyV m0 hKey
  subst m0
  obtain ⟨bs, hlen4, hbVal⟩ := constant_typed_field_tuple (n := 4)
    (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rcases bs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  all_goals simp at hlen4
  rw [hbVal, matchPattern_bind] at hM0; cases hM0
  -- (u0, u1) = UInt8::from_fields(b[0], b[1])
  obtain ⟨pV, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl)
    (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil)) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨b0, b1, hb0, hb1, hx0, hx1, rfl, hm1⟩ := u8_from_fields_eval_sound hF1
  subst m1
  have hpat1 : W.matchPattern [] h (.tuple [.bind "u0", .bind "u1"]) (.tuple [.field (b0 : F), .field (b1 : F)]) =
      .ok (some [("u0", .field (b0 : F)), ("u1", .field (b1 : F))]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat1] at hM1; cases hM1
  -- b2_bits = raw_bit_decomposition(b[2])
  obtain ⟨b2V, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨rfl, hm2'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil) vs2 m2' hA2
  subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hLook2, hVal2, hm2⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF2
  subst m2
  obtain ⟨b2, hb2, hx2, hBits2⟩ := lookup_rawBitDecomp_inv hLook2
  have hx2F := Value.field.inj hx2
  rw [hVal2, hBits2, matchPattern_bind] at hM2; cases hM2
  -- b3_bits = raw_bit_decomposition(b[3])
  obtain ⟨b3V, m3, bs3, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨rfl, hm3'⟩ := (evalArgsTo_cons (evalTo_index (evalTo_var (n := "b") rfl) rfl) evalArgsTo_nil) vs3 m3' hA3
  subst m3'; simp only [instanceName_plain_some] at hF3
  obtain ⟨row3, hLook3, hVal3, hm3⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF3
  subst m3
  obtain ⟨b3, hb3, hx3, hBits3⟩ := lookup_rawBitDecomp_inv hLook3
  have hx3F := Value.field.inj hx3
  rw [hVal3, hBits3, matchPattern_bind] at hM3; cases hM3
  -- Recomposition
  obtain ⟨hwEq, body⟩ := step_assertEq (evalTo_var (n := "w") rfl)
    (evalTo_add (evalTo_add (evalTo_add
      (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u0") rfl) evalArgsTo_nil) (fun _ _ e => u8_to_field_eval_sound e))
      (evalTo_mul (evalTo_lit 256) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u1") rfl) evalArgsTo_nil) (fun _ _ e => u8_to_field_eval_sound e))))
      (evalTo_mul (evalTo_lit 65536) (evalTo_index (evalTo_var (n := "b") rfl) rfl)))
      (evalTo_mul (evalTo_lit 16777216) (evalTo_index (evalTo_var (n := "b") rfl) rfl))) body
  -- Step through straight-line algebra (keep intermediate field expressions compact!)
  set e0N := b2 / 128 % 2
  set sN := b3 / 128 % 2
  set eN := e0N + 2 * (b3 % 128)
  set fN := b0 + 256 * b1 + 65536 * (b2 % 128)
  have hf_eq : ((b0 : F) + 256 * (b1 : F) + 65536 * (x2 - 128 * ((b2 / 2 ^ 7 % 2 : Nat) : F))) = (fN : F) := by
    rw [hx2F]
    have h2 : b2 = b2 % 128 + 128 * (b2 / 128 % 2) := by omega
    have h2F : (b2 : F) - 128 * ((b2 / 2 ^ 7 % 2 : Nat) : F) = ((b2 % 128 : Nat) : F) := by
      have hc : ((b2 : Nat) : F) = ((b2 % 128 + 128 * (b2 / 128 % 2) : Nat) : F) := congrArg Nat.cast h2
      push_cast at hc
      linear_combination hc
    rw [h2F]; push_cast [fN]; ring
  have he_eq : (((b2 / 2 ^ 7 % 2 : Nat) : F) + 2 * (x3 - 128 * ((b3 / 2 ^ 7 % 2 : Nat) : F))) = (eN : F) := by
    rw [hx3F]
    have h3 : b3 = b3 % 128 + 128 * (b3 / 128 % 2) := by omega
    have h3F : (b3 : F) - 128 * ((b3 / 2 ^ 7 % 2 : Nat) : F) = ((b3 % 128 : Nat) : F) := by
      have hc : ((b3 : Nat) : F) = ((b3 % 128 + 128 * (b3 / 128 % 2) : Nat) : F) := congrArg Nat.cast h3
      push_cast at hc
      linear_combination hc
    rw [h3F]; push_cast [eN, e0N]; ring
  have hb2_7 : b2 / 2 ^ 7 % 2 = eN % 2 := by unfold eN e0N; omega
  have hb3_0 : b3 / 2 ^ 0 % 2 = eN / 2 % 2 := by unfold eN e0N; omega
  have hb3_1 : b3 / 2 ^ 1 % 2 = eN / 4 % 2 := by unfold eN e0N; omega
  have hb3_2 : b3 / 2 ^ 2 % 2 = eN / 8 % 2 := by unfold eN e0N; omega
  have hb3_3 : b3 / 2 ^ 3 % 2 = eN / 16 % 2 := by unfold eN e0N; omega
  have hb3_4 : b3 / 2 ^ 4 % 2 = eN / 32 % 2 := by unfold eN e0N; omega
  have hb3_5 : b3 / 2 ^ 5 % 2 = eN / 64 % 2 := by unfold eN e0N; omega
  have hb3_6 : b3 / 2 ^ 6 % 2 = eN / 128 % 2 := by unfold eN e0N; omega
  have heLt : eN < 256 := by unfold eN e0N; omega
  have his255_eq :
      ((((b2 / 2 ^ 7 % 2 : Nat) : F) * ((b3 / 2 ^ 0 % 2 : Nat) : F)) *
        (((b3 / 2 ^ 1 % 2 : Nat) : F) * ((b3 / 2 ^ 2 % 2 : Nat) : F))) *
      ((((b3 / 2 ^ 3 % 2 : Nat) : F) * ((b3 / 2 ^ 4 % 2 : Nat) : F)) *
        (((b3 / 2 ^ 5 % 2 : Nat) : F) * ((b3 / 2 ^ 6 % 2 : Nat) : F))) =
      if eN = 255 then (1 : F) else 0 := by
    rw [hb2_7, hb3_0, hb3_1, hb3_2, hb3_3, hb3_4, hb3_5, hb3_6]
    exact byte_bit_prod_eq_255 eN heLt
  have hisSub_eq :
      (((1 - ((b2 / 2 ^ 7 % 2 : Nat) : F)) * (1 - ((b3 / 2 ^ 0 % 2 : Nat) : F))) *
        ((1 - ((b3 / 2 ^ 1 % 2 : Nat) : F)) * (1 - ((b3 / 2 ^ 2 % 2 : Nat) : F)))) *
      (((1 - ((b3 / 2 ^ 3 % 2 : Nat) : F)) * (1 - ((b3 / 2 ^ 4 % 2 : Nat) : F))) *
        ((1 - ((b3 / 2 ^ 5 % 2 : Nat) : F)) * (1 - ((b3 / 2 ^ 6 % 2 : Nat) : F)))) =
      if eN = 0 then (1 : F) else 0 := by
    rw [hb2_7, hb3_0, hb3_1, hb3_2, hb3_3, hb3_4, hb3_5, hb3_6]
    exact byte_bit_prod_eq_0 eN heLt
  have body := step_let_bind (nm := "e0") (evalTo_index (evalTo_var (n := "b2_bits") rfl) rfl) body
  have body := step_let_bind (nm := "f_hi") (evalTo_sub (evalTo_index (evalTo_var (n := "b") rfl) rfl)
    (evalTo_mul (evalTo_lit 128) (evalTo_var (n := "e0") rfl))) body
  have body := step_let_bind (nm := "s") (v := .field (sN : F))
    (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl) body
  have body := step_let_bind (nm := "e_hi") (evalTo_sub (evalTo_index (evalTo_var (n := "b") rfl) rfl)
    (evalTo_mul (evalTo_lit 128) (evalTo_var (n := "s") rfl))) body
  have body := step_let_bind (nm := "e") (v := .field (eN : F))
    (by
      rw [← he_eq]
      exact evalTo_add (evalTo_var (n := "e0") rfl)
        (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "e_hi") rfl))) body
  have body := step_let_bind (nm := "f") (v := .field (fN : F))
    (by
      rw [← hf_eq]
      exact evalTo_add (evalTo_add
        (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u0") rfl) evalArgsTo_nil) (fun _ _ e => u8_to_field_eval_sound e))
        (evalTo_mul (evalTo_lit 256) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "u1") rfl) evalArgsTo_nil) (fun _ _ e => u8_to_field_eval_sound e))))
        (evalTo_mul (evalTo_lit 65536) (evalTo_var (n := "f_hi") rfl))) body
  have body := step_let_bind (nm := "e01") (evalTo_mul (evalTo_var (n := "e0") rfl) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl)) body
  have body := step_let_bind (nm := "e23") (evalTo_mul (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl)) body
  have body := step_let_bind (nm := "e45") (evalTo_mul (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl)) body
  have body := step_let_bind (nm := "e67") (evalTo_mul (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl)) body
  have body := step_let_bind (nm := "is_255") (v := .field (if eN = 255 then 1 else 0))
    (by
      rw [← his255_eq]
      exact evalTo_mul (evalTo_mul (evalTo_var (n := "e01") rfl) (evalTo_var (n := "e23") rfl))
        (evalTo_mul (evalTo_var (n := "e45") rfl) (evalTo_var (n := "e67") rfl))) body
  have body := step_let_bind (nm := "z01") (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "e0") rfl))
    (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))) body
  have body := step_let_bind (nm := "z23") (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))
    (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))) body
  have body := step_let_bind (nm := "z45") (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))
    (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))) body
  have body := step_let_bind (nm := "z67") (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))
    (evalTo_sub (evalTo_lit 1) (evalTo_index (evalTo_var (n := "b3_bits") rfl) rfl))) body
  have body := step_let_bind (nm := "is_sub") (v := .field (if eN = 0 then 1 else 0))
    (by
      rw [← hisSub_eq]
      exact evalTo_mul (evalTo_mul (evalTo_var (n := "z01") rfl) (evalTo_var (n := "z23") rfl))
        (evalTo_mul (evalTo_var (n := "z45") rfl) (evalTo_var (n := "z67") rfl))) body
  have body := step_let_bind (nm := "m") (evalTo_add (evalTo_var (n := "f") rfl)
    (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "is_sub") rfl)) (evalTo_lit 8388608))) body
  have body := step_let_bind (nm := "e_shifted") (evalTo_add (evalTo_var (n := "e") rfl) (evalTo_var (n := "is_sub") rfl)) body
  have body := step_let_bind (nm := "is_zero") (evalTo_mul (evalTo_var (n := "is_sub") rfl)
    (evalTo_call (evalArgsTo_cons (evalTo_var (n := "f") rfl) evalArgsTo_nil) (fun _ _ e => is_zero_eval_sound e))) body
  obtain ⟨rfl, rfl⟩ := (evalTo_array
    (evalArgsTo_cons (evalTo_var (n := "s") rfl)
    (evalArgsTo_cons (evalTo_var (n := "e") rfl)
    (evalArgsTo_cons (evalTo_var (n := "f") rfl)
    (evalArgsTo_cons (evalTo_var (n := "m") rfl)
    (evalArgsTo_cons (evalTo_var (n := "e_shifted") rfl)
    (evalArgsTo_cons (evalTo_var (n := "is_zero") rfl)
    (evalArgsTo_cons (evalTo_var (n := "is_255") rfl) evalArgsTo_nil)))))))) r h' body
  set w32 : UInt32 := UInt32.ofNat (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
  have hwNat : w32.toNat = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 := by
    simp only [w32, UInt32.toNat_ofNat']; omega
  have hSign : fp32Sign w32 = sN := by unfold fp32Sign sN; rw [hwNat]; omega
  have hExp : fp32ExpField w32 = eN := by unfold fp32ExpField eN e0N; rw [hwNat]; omega
  have hFrac : fp32Frac w32 = fN := by unfold fp32Frac fN; rw [hwNat]; omega
  refine ⟨w32, ?_, ?_, rfl⟩
  · rw [hwEq, hx2F, hx3F, hwNat]; push_cast; ring
  · rw [hSign, hExp, hFrac]
    have hSigEq : fp32Sig w32 = if eN = 0 then fN else 2 ^ 23 + fN := by
      unfold fp32Sig; rw [hExp, hFrac]
    have hZiff : isZero32 w32 ↔ eN = 0 ∧ fN = 0 := by
      unfold isZero32; rw [hExp, hFrac]
    have hfZeroIff : (fN : F) = 0 ↔ fN = 0 := natCast_eq_zero_iff (by have := modulus_eq; unfold fN; omega)
    have h4 : (fN : F) + (1 - (if eN = 0 then (1 : F) else 0)) * 8388608 = (fp32Sig w32 : F) := by
      rw [hSigEq]
      by_cases he0 : eN = 0
      · simp [he0]
      · simp [he0]; ring
    have h5 : (eN : F) + (if eN = 0 then (1 : F) else 0) = ((eN + if eN = 0 then 1 else 0 : Nat) : F) := by
      by_cases he0 : eN = 0 <;> simp [he0]
    have h6 : (if eN = 0 then (1 : F) else 0) * (if (fN : F) = 0 then (1 : F) else 0) =
        if isZero32 w32 then (1 : F) else 0 := by
      by_cases he0 : eN = 0
      · by_cases hf0 : fN = 0
        · simp [hZiff, he0, hf0]
        · have hfne : (fN : F) ≠ 0 := fun h => hf0 (hfZeroIff.mp h)
          simp [hZiff, he0, hf0, hfne]
      · simp [hZiff, he0]
    congr 1; simp only [List.cons.injEq, Value.field.injEq, true_and, and_true]
    exact ⟨h4, h5, h6⟩

/-! ## Section 5: Core `check_rne_right` & `check_rne_1limb` `EvalFn` Soundness -/

set_option maxRecDepth 2048 in
theorem check_rne_right_eval_sound {sr nVal eOff eo fo : Nat}
    {eTruncF qF gF rBitF sTailF remF tailF : F} {r : SourceValue F} {h h' : Heap F}
    (hsr : sr < 2) (hNpos : 0 < nVal) (hNlt : nVal < 2 ^ 54)
    (heOffLo : 2 ≤ eOff) (heOffHi : eOff ≤ 508)
    (heoLt : eo < 256) (hfoLt : fo < 2 ^ 23) (zeroSign : Bool)
    (ev : EvalFn W "Fp32Hinted::check_rne_right"
      [.field (nVal : F), .field (eOff : F), .field (eo : F), .field (fo : F),
       .field eTruncF, .field qF, .field gF, .field rBitF, .field sTailF, .field remF, .field tailF]
      h r h') :
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (nVal : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300)) zeroSign =
      fp32Pack sr eo fo ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_rne_right (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_rne_right] at body
  have hmod := modulus_eq
  -- let _ = UInt8::from_field(e_trunc)
  obtain ⟨_, m0, bs0, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨rfl, hm0'⟩ := (evalArgsTo_cons (evalTo_var (n := "e_trunc") rfl) evalArgsTo_nil) vs0 m0' hA0
  subst m0'; simp only [instanceName_plain_some] at hF0
  obtain ⟨et, het256, rfl, rfl, hm0⟩ := u8_from_field_eval_sound hF0
  subst m0; rw [matchPattern_wildcard] at hM0; cases hM0
  -- constrain_eq!(Fields::is_zero(e_trunc - 255), 0)
  obtain ⟨hNot255, body⟩ := step_assertEq
    (evalTo_call (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "e_trunc") rfl) (evalTo_lit 255)) evalArgsTo_nil)
      (fun _ _ e => is_zero_eval_sound e)) (evalTo_lit 0) body
  have het255 : et < 255 := by
    by_contra hge
    have heq : et = 255 := by omega
    subst heq; simp at hNot255
  -- is_sub_t, e_trunc_off, sh, p_sh
  have hetZeroIff : (et : F) = 0 ↔ et = 0 := natCast_eq_zero_iff (lt_trans het256 (by decide))
  set isSubN : Nat := if et = 0 then 1 else 0
  have hisSubLe : isSubN ≤ 1 := by unfold isSubN; split <;> omega
  have hisSubF : (if (et : F) = 0 then (1 : F) else 0) = (isSubN : F) := by
    by_cases h0 : et = 0 <;> simp [h0, isSubN, hetZeroIff]
  have body := step_let_bind (nm := "is_sub_t") (v := .field (isSubN : F))
    (by
      rw [← hisSubF]
      exact evalTo_call (evalArgsTo_cons (evalTo_var (n := "e_trunc") rfl) evalArgsTo_nil)
        (fun _ _ e => is_zero_eval_sound e)) body
  set eTruncOff : Nat := et + isSubN + 150
  have heTruncOffB : 151 ≤ eTruncOff ∧ eTruncOff ≤ 405 := by unfold eTruncOff isSubN; split <;> omega
  have body := step_let_bind (nm := "e_trunc_off") (v := .field (eTruncOff : F))
    (by
      have hc : (et : F) + (isSubN : F) + 150 = (eTruncOff : F) := by push_cast [eTruncOff]; ring
      rw [← hc]
      exact evalTo_add (evalTo_add (evalTo_var (n := "e_trunc") rfl) (evalTo_var (n := "is_sub_t") rfl)) (evalTo_lit 150)) body
  have body := step_let_bind (nm := "sh") (evalTo_sub (evalTo_var (n := "e_trunc_off") rfl) (evalTo_var (n := "e_off") rfl)) body
  -- p_sh = pow2_u6(sh)
  obtain ⟨pV, m1, bs1, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_var (n := "sh") rfl) evalArgsTo_nil) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨sh, hsh64, hshEqF, rfl, hm1⟩ := pow2_u6_eval_sound hF1
  subst m1; rw [matchPattern_bind] at hM1; cases hM1
  have hshNat : eTruncOff = eOff + sh := by
    have hf : ((eOff + sh : Nat) : F) = (eTruncOff : F) := by push_cast; linear_combination -hshEqF
    exact (natCast_inj (by omega) (by omega) hf).symm
  -- check_le_u56(sh, 54)
  obtain ⟨_, m2, bs2, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨rfl, hm2'⟩ := (evalArgsTo_cons (evalTo_var (n := "sh") rfl)
    (evalArgsTo_cons (evalTo_lit 54) evalArgsTo_nil)) vs2 m2' hA2
  subst m2'; simp only [instanceName_plain_some, hshEqF] at hF2
  obtain ⟨hsh54, rfl, hm2⟩ := check_le_u56_eval_sound (yn := 54) (by omega) (by omega) hF2
  subst m2; rw [matchPattern_wildcard] at hM2; cases hM2
  -- q_max = pow2_u6(54 - sh)
  obtain ⟨qmV, m3, bs3, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨rfl, hm3'⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_lit 54) (evalTo_var (n := "sh") rfl)) evalArgsTo_nil) vs3 m3' hA3
  subst m3'; simp only [instanceName_plain_some, hshEqF] at hF3
  have h54sub : (54 : F) - (sh : F) = ((54 - sh : Nat) : F) := by rw [Nat.cast_sub hsh54]; norm_num
  rw [h54sub] at hF3
  obtain ⟨km, hkm64, hkmEq, rfl, hm3⟩ := pow2_u6_eval_sound hF3
  have hkm : km = 54 - sh := (natCast_inj (by omega) (by omega) hkmEq).symm
  subst hkm; subst m3; rw [matchPattern_bind] at hM3; cases hM3
  -- lsb = check_q_lsb(q)
  obtain ⟨lsbV, m4, bs4, hC4, hM4, body⟩ := body.letValue_inv
  obtain ⟨vs4, m4', hA4, hF4⟩ := hC4.call_inv
  obtain ⟨rfl, hm4'⟩ := (evalArgsTo_cons (evalTo_var (n := "q") rfl) evalArgsTo_nil) vs4 m4' hA4
  subst m4'; simp only [instanceName_plain_some] at hF4
  obtain ⟨q, hq24, rfl, rfl, hm4⟩ := check_q_lsb_eval_sound hF4
  subst m4; rw [matchPattern_bind] at hM4; cases hM4
  -- check_lt_u56(q, q_max)
  obtain ⟨_, m5, bs5, hC5, hM5, body⟩ := body.letValue_inv
  obtain ⟨vs5, m5', hA5, hF5⟩ := hC5.call_inv
  obtain ⟨rfl, hm5'⟩ := (evalArgsTo_cons (evalTo_var (n := "q") rfl)
    (evalArgsTo_cons (evalTo_var (n := "q_max") rfl) evalArgsTo_nil)) vs5 m5' hA5
  subst m5'; simp only [instanceName_plain_some] at hF5
  have h2pow54 : 2 ^ (54 - sh) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hqMax, rfl, hm5⟩ := check_lt_u56_eval_sound (by omega) h2pow54 hF5
  subst m5; rw [matchPattern_wildcard] at hM5; cases hM5
  -- q_off = q - (1 - is_sub_t) * 8388608; check_u56(q_off); check_lt_u56(q_off, 8388608)
  have body := step_let_bind (nm := "q_off")
    (evalTo_sub (evalTo_var (n := "q") rfl)
      (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "is_sub_t") rfl)) (evalTo_lit 8388608))) body
  obtain ⟨_, m6, bs6, hC6, hM6, body⟩ := body.letValue_inv
  obtain ⟨vs6, m6', hA6, hF6⟩ := hC6.call_inv
  obtain ⟨rfl, hm6'⟩ := (evalArgsTo_cons (evalTo_var (n := "q_off") rfl) evalArgsTo_nil) vs6 m6' hA6
  subst m6'; simp only [instanceName_plain_some] at hF6
  obtain ⟨qOff, hqOff56, hqOffEq, rfl, hm6⟩ := check_u56_eval_sound hF6
  subst m6; rw [matchPattern_wildcard] at hM6; cases hM6
  obtain ⟨_, m7, bs7, hC7, hM7, body⟩ := body.letValue_inv
  obtain ⟨vs7, m7', hA7, hF7⟩ := hC7.call_inv
  obtain ⟨rfl, hm7'⟩ := (evalArgsTo_cons (evalTo_var (n := "q_off") rfl)
    (evalArgsTo_cons (evalTo_lit 8388608) evalArgsTo_nil)) vs7 m7' hA7
  subst m7'; simp only [instanceName_plain_some, hqOffEq] at hF7
  obtain ⟨hqOff23, rfl, hm7⟩ := check_lt_u56_eval_sound (yn := 8388608) hqOff56 (by omega) hF7
  subst m7; rw [matchPattern_wildcard] at hM7; cases hM7
  have hnorm : if et = 0 then q < 2 ^ 23 else 2 ^ 23 ≤ q ∧ q < 2 ^ 24 := by
    by_cases h0 : et = 0
    · simp only [h0, ↓reduceIte]
      have h1 : (q : F) = (qOff : F) := by simpa [isSubN, h0] using hqOffEq
      have h2 := natCast_inj (by omega) (by omega) h1
      omega
    · simp only [h0, ↓reduceIte]
      have h1 : (q : F) = ((2 ^ 23 + qOff : Nat) : F) := by
        have hsub0 : isSubN = 0 := by simp [isSubN, h0]
        rw [hsub0] at hqOffEq; push_cast; linear_combination hqOffEq
      have h2 := natCast_inj (by omega) (by omega) h1
      omega
  -- check_u56(rem); check_lt_u56(rem, p_sh)
  obtain ⟨_, m8, bs8, hC8, hM8, body⟩ := body.letValue_inv
  obtain ⟨vs8, m8', hA8, hF8⟩ := hC8.call_inv
  obtain ⟨rfl, hm8'⟩ := (evalArgsTo_cons (evalTo_var (n := "rem") rfl) evalArgsTo_nil) vs8 m8' hA8
  subst m8'; simp only [instanceName_plain_some] at hF8
  obtain ⟨rem, hrem56, rfl, rfl, hm8⟩ := check_u56_eval_sound hF8
  subst m8; rw [matchPattern_wildcard] at hM8; cases hM8
  obtain ⟨_, m9, bs9, hC9, hM9, body⟩ := body.letValue_inv
  obtain ⟨vs9, m9', hA9, hF9⟩ := hC9.call_inv
  obtain ⟨rfl, hm9'⟩ := (evalArgsTo_cons (evalTo_var (n := "rem") rfl)
    (evalArgsTo_cons (evalTo_var (n := "p_sh") rfl) evalArgsTo_nil)) vs9 m9' hA9
  subst m9'; simp only [instanceName_plain_some] at hF9
  have h2sh56 : 2 ^ sh ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hremLt, rfl, hm9⟩ := check_lt_u56_eval_sound hrem56 h2sh56 hF9
  subst m9; rw [matchPattern_wildcard] at hM9; cases hM9
  -- Exact division `n_val = q * 2^sh + rem` in Nat (ZERO Goldilocks wraparound!)
  obtain ⟨hDivF, body⟩ := step_assertEq (evalTo_var (n := "n_val") rfl)
    (evalTo_add (evalTo_mul (evalTo_var (n := "q") rfl) (evalTo_var (n := "p_sh") rfl))
      (evalTo_var (n := "rem") rfl)) body
  have hdiv : nVal = q * 2 ^ sh + rem := by
    have hprod_le : q * 2 ^ sh + rem < 2 ^ 54 := by
      have h1 : q + 1 ≤ 2 ^ (54 - sh) := by omega
      calc q * 2 ^ sh + rem < q * 2 ^ sh + 2 ^ sh := Nat.add_lt_add_left hremLt _
        _ = (q + 1) * 2 ^ sh := by ring
        _ ≤ 2 ^ (54 - sh) * 2 ^ sh := Nat.mul_le_mul_right _ h1
        _ = 2 ^ 54 := by rw [← Nat.pow_add, Nat.sub_add_cancel hsh54]
    have hmod := modulus_eq
    have hf : (nVal : F) = ((q * 2 ^ sh + rem : Nat) : F) := by simp only [Nat.cast_add, Nat.cast_mul]; exact hDivF
    exact natCast_inj (by omega) (by omega) hf
  -- Boolean constraints on g, r_bit, s_tail
  obtain ⟨hgB, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "g") rfl) (evalTo_sub (evalTo_var (n := "g") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hrB, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "r_bit") rfl) (evalTo_sub (evalTo_var (n := "r_bit") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨hsB, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "s_tail") rfl) (evalTo_sub (evalTo_var (n := "s_tail") rfl) (evalTo_lit 1))) (evalTo_lit 0) body
  obtain ⟨gN, hg01, rfl⟩ : ∃ gN : Nat, (gN = 0 ∨ gN = 1) ∧ gF = (gN : F) := by
    rcases bool_of_mul_sub_one hgB with h0 | h1
    · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    · exact ⟨1, Or.inr rfl, by simpa using h1⟩
  obtain ⟨rN, hr01, rfl⟩ : ∃ rN : Nat, (rN = 0 ∨ rN = 1) ∧ rBitF = (rN : F) := by
    rcases bool_of_mul_sub_one hrB with h0 | h1
    · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    · exact ⟨1, Or.inr rfl, by simpa using h1⟩
  obtain ⟨sN, hs01, rfl⟩ : ∃ sN : Nat, (sN = 0 ∨ sN = 1) ∧ sTailF = (sN : F) := by
    rcases bool_of_mul_sub_one hsB with h0 | h1
    · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    · exact ⟨1, Or.inr rfl, by simpa using h1⟩
  -- Match on `sh` (0, 1, or ≥ 2)
  obtain ⟨_, mSh, bsSh, hMatchSh, hMSh, body⟩ := body.letValue_inv
  obtain ⟨inpSh, mSc, bsSc, brSc, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchSh
  obtain ⟨rfl, hmSc⟩ := evalTo_var (n := "sh") rfl inpSh mSc hScrut; subst mSc
  have hbits : ((sh = 0 ∧ rem = 0 ∧ gN = 0 ∧ rN = 0 ∧ sN = 0) ∨
      (sh = 1 ∧ rem = gN ∧ rN = 0 ∧ sN = 0) ∨
      (2 ≤ sh ∧ ∃ tail : Nat, tail < 2 ^ (sh - 2) ∧
        rem = gN * 2 ^ (sh - 1) + rN * 2 ^ (sh - 2) + tail ∧ (sN = 1 ↔ tail ≠ 0))) ∧ mSh = h := by
    by_cases hsh0 : sh = 0
    · subst hsh0
      simp only [hshEqF, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨hrem0, hBr⟩ := step_assertEq (evalTo_var (n := "rem") rfl) (evalTo_lit 0) hBr
      obtain ⟨hg0, hBr⟩ := step_assertEq (evalTo_var (n := "g") rfl) (evalTo_lit 0) hBr
      obtain ⟨hr0, hBr⟩ := step_assertEq (evalTo_var (n := "r_bit") rfl) (evalTo_lit 0) hBr
      obtain ⟨hs0, hBr⟩ := step_assertEq (evalTo_var (n := "s_tail") rfl) (evalTo_lit 0) hBr
      obtain ⟨_, hmSh⟩ := evalTo_lit 0 _ mSh hBr
      have hmod := modulus_eq
      exact ⟨Or.inl ⟨rfl, natCast_inj (by omega) (by omega) hrem0, natCast_inj (by omega) (by omega) hg0,
        natCast_inj (by omega) (by omega) hr0, natCast_inj (by omega) (by omega) hs0⟩, hmSh⟩
    · by_cases hsh1 : sh = 1
      · subst hsh1
        have hne0 : ¬ ((0 : F) = 1) := by decide
        simp only [hshEqF, Nat.cast_one, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings, hne0, ↓reduceIte, pure, Except.pure, bind, Except.bind,
          Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSel
        rcases hSel with ⟨rfl, rfl⟩
        obtain ⟨hremG, hBr⟩ := step_assertEq (evalTo_var (n := "rem") rfl) (evalTo_var (n := "g") rfl) hBr
        obtain ⟨hr0, hBr⟩ := step_assertEq (evalTo_var (n := "r_bit") rfl) (evalTo_lit 0) hBr
        obtain ⟨hs0, hBr⟩ := step_assertEq (evalTo_var (n := "s_tail") rfl) (evalTo_lit 0) hBr
        obtain ⟨_, hmSh⟩ := evalTo_lit 0 _ mSh hBr
        exact ⟨Or.inr (Or.inl ⟨rfl, natCast_inj (by omega) (by omega) hremG,
          natCast_inj (by omega) (by omega) hr0, natCast_inj (by omega) (by omega) hs0⟩), hmSh⟩
      · have hge2 : 2 ≤ sh := by omega
        have hne0 : ¬ ((0 : F) = (sh : F)) := fun h => hsh0 (natCast_inj (by omega) (by decide) h.symm)
        have hne1 : ¬ ((1 : F) = (sh : F)) := fun h => hsh1 (natCast_inj (by omega) (by decide) h.symm)
        simp only [hshEqF, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          hne0, hne1, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hSel
        rcases hSel with ⟨rfl, rfl⟩
        have hqPow : ((2 ^ sh : Nat) : F) / 4 = ((2 ^ (sh - 2) : Nat) : F) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
          have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; ring
          rw [this, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ four_ne_zero]
          simp
        have hBr := step_let_bind (nm := "quarter") (v := .field ((2 ^ (sh - 2) : Nat) : F))
          (by rw [← hqPow]; exact evalTo_div four_ne_zero (evalTo_var (n := "p_sh") rfl) (evalTo_lit 4)) hBr
        obtain ⟨_, mT1, bsT1, hCT1, hMT1, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsT1, mT1', hAT1, hFT1⟩ := hCT1.call_inv
        obtain ⟨rfl, hmT1'⟩ := (evalArgsTo_cons (evalTo_var (n := "tail") rfl) evalArgsTo_nil) vsT1 mT1' hAT1
        subst mT1'; simp only [instanceName_plain_some] at hFT1
        obtain ⟨tail, htail56, htailEq, rfl, hmT1⟩ := check_u56_eval_sound hFT1
        subst mT1; rw [matchPattern_wildcard] at hMT1; cases hMT1
        obtain ⟨_, mT2, bsT2, hCT2, hMT2, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsT2, mT2', hAT2, hFT2⟩ := hCT2.call_inv
        obtain ⟨rfl, hmT2'⟩ := (evalArgsTo_cons (evalTo_var (n := "tail") rfl)
          (evalArgsTo_cons (evalTo_var (n := "quarter") rfl) evalArgsTo_nil)) vsT2 mT2' hAT2
        subst mT2'; simp only [instanceName_plain_some, htailEq] at hFT2
        have hqLe56 : 2 ^ (sh - 2) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨htailLt, rfl, hmT2⟩ := check_lt_u56_eval_sound htail56 hqLe56 hFT2
        subst mT2; rw [matchPattern_wildcard] at hMT2; cases hMT2
        obtain ⟨hRemF, hBr⟩ := step_assertEq (evalTo_var (n := "rem") rfl)
          (evalTo_add (evalTo_add
            (evalTo_mul (evalTo_var (n := "g") rfl) (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "quarter") rfl)))
            (evalTo_mul (evalTo_var (n := "r_bit") rfl) (evalTo_var (n := "quarter") rfl)))
            (evalTo_var (n := "tail") rfl)) hBr
        obtain ⟨hStF, hBr⟩ := step_assertEq (evalTo_var (n := "s_tail") rfl)
          (evalTo_sub (evalTo_lit 1) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "tail") rfl) evalArgsTo_nil)
            (fun _ _ e => is_zero_eval_sound e))) hBr
        obtain ⟨_, hmSh⟩ := evalTo_lit 0 _ mSh hBr
        have h2q : 2 * 2 ^ (sh - 2) = 2 ^ (sh - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
          have : k + 2 - 1 = k + 1 := by omega
          rw [this, Nat.pow_succ]; simp; ring
        have hremNat : rem = gN * 2 ^ (sh - 1) + rN * 2 ^ (sh - 2) + tail := by
          have hmod := modulus_eq
          have hqLt : 2 ^ (sh - 2) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by omega) (by omega)
          have h2Lt : 2 ^ (sh - 1) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by omega) (by omega)
          have hbound : gN * 2 ^ (sh - 1) + rN * 2 ^ (sh - 2) + tail < modulus := by
            rcases hg01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;> omega
          have hf : (rem : F) = ((gN * 2 ^ (sh - 1) + rN * 2 ^ (sh - 2) + tail : Nat) : F) := by
            rw [hRemF, htailEq, ← h2q]; push_cast; ring
          exact natCast_inj (by omega) hbound hf
        have hsIff : sN = 1 ↔ tail ≠ 0 := by
          rw [htailEq] at hStF
          have ht0Iff : (tail : F) = 0 ↔ tail = 0 := natCast_eq_zero_iff (by have := modulus_eq; omega)
          by_cases ht0 : tail = 0
          · simp only [ht0, Nat.cast_zero, ↓reduceIte, sub_self] at hStF
            have hs0 : sN = 0 := natCast_inj (by omega) (by decide) hStF
            simp [hs0, ht0]
          · have htne : (tail : F) ≠ 0 := fun h => ht0 (ht0Iff.mp h)
            simp only [htne, ↓reduceIte, sub_zero] at hStF
            have hs1 : sN = 1 := natCast_inj (by omega) (by decide) hStF
            simp [hs1, ht0]
        exact ⟨Or.inr (Or.inr ⟨hge2, tail, htailLt, hremNat, hsIff⟩), hmSh⟩
  obtain ⟨hbits, rfl⟩ := hbits
  rw [matchPattern_wildcard] at hMSh; cases hMSh
  -- Tie-to-even rounding & carry-out
  set belowN : Nat := rN + sN - rN * sN
  set incN : Nat := gN * (belowN + q % 2 - belowN * (q % 2))
  set qRndN : Nat := q + incN
  have hbelowF : (rN : F) + (sN : F) - (rN : F) * (sN : F) = (belowN : F) := by
    rcases hr01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> simp [belowN]
  have hbelow01 : belowN = 0 ∨ belowN = 1 := by
    rcases hr01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> simp [belowN]
  have hincF : (gN : F) * ((belowN : F) + ((q % 2 : Nat) : F) - (belowN : F) * ((q % 2 : Nat) : F)) = (incN : F) := by
    rcases hg01 with rfl | rfl <;> rcases hbelow01 with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [incN, hb, hq]
  have hqRndF : (q : F) + (incN : F) = (qRndN : F) := by push_cast [qRndN]; ring
  have body := step_let_bind (nm := "below_half") (v := .field (belowN : F))
    (by
      rw [← hbelowF]
      exact evalTo_sub (evalTo_add (evalTo_var (n := "r_bit") rfl) (evalTo_var (n := "s_tail") rfl))
        (evalTo_mul (evalTo_var (n := "r_bit") rfl) (evalTo_var (n := "s_tail") rfl))) body
  have body := step_let_bind (nm := "inc") (v := .field (incN : F))
    (by
      rw [← hincF]
      exact evalTo_mul (evalTo_var (n := "g") rfl)
        (evalTo_sub (evalTo_add (evalTo_var (n := "below_half") rfl) (evalTo_var (n := "lsb") rfl))
          (evalTo_mul (evalTo_var (n := "below_half") rfl) (evalTo_var (n := "lsb") rfl)))) body
  have body := step_let_bind (nm := "q_rnd") (v := .field (qRndN : F))
    (by rw [← hqRndF]; exact evalTo_add (evalTo_var (n := "q") rfl) (evalTo_var (n := "inc") rfl)) body
  have hinc01 : incN ≤ 1 := by
    rcases hg01 with rfl | rfl <;> rcases hbelow01 with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [incN, hb, hq]
  have hq23Iff : (qRndN : F) - 8388608 = 0 ↔ qRndN = 2 ^ 23 := by
    rw [sub_eq_zero]; constructor
    · intro h; exact natCast_inj (by omega) (by decide) h
    · intro h; rw [h]; norm_num
  have hq24Iff : (qRndN : F) - 16777216 = 0 ↔ qRndN = 2 ^ 24 := by
    rw [sub_eq_zero]; constructor
    · intro h; exact natCast_inj (by omega) (by decide) h
    · intro h; rw [h]; norm_num
  set carryN : Nat := if et = 0 then (if qRndN = 2 ^ 23 then 1 else 0) else (if qRndN = 2 ^ 24 then 1 else 0)
  have body := step_let_bind (nm := "carry_sub") (evalTo_mul (evalTo_var (n := "is_sub_t") rfl)
    (evalTo_call (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "q_rnd") rfl) (evalTo_lit 8388608)) evalArgsTo_nil)
      (fun _ _ e => is_zero_eval_sound e))) body
  have body := step_let_bind (nm := "carry_norm") (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "is_sub_t") rfl))
    (evalTo_call (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "q_rnd") rfl) (evalTo_lit 16777216)) evalArgsTo_nil)
      (fun _ _ e => is_zero_eval_sound e))) body
  have hcarryF : (isSubN : F) * (if (qRndN : F) - 8388608 = 0 then 1 else 0) +
      (1 - (isSubN : F)) * (if (qRndN : F) - 16777216 = 0 then 1 else 0) = (carryN : F) := by
    by_cases h0 : et = 0
    · by_cases h23 : qRndN = 2 ^ 23
      · rw [hq23Iff.mpr h23]
        simp only [carryN, isSubN, h0, h23, ↓reduceIte, Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
      · have hne : (qRndN : F) - 8388608 ≠ 0 := fun h => h23 (hq23Iff.mp h)
        simp only [carryN, isSubN, h0, h23, hne, ↓reduceIte, Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
    · by_cases h24 : qRndN = 2 ^ 24
      · rw [hq24Iff.mpr h24]
        simp only [carryN, isSubN, h0, h24, ↓reduceIte, Nat.cast_zero, Nat.cast_one, sub_zero, zero_mul, zero_add, one_mul]
      · have hne : (qRndN : F) - 16777216 ≠ 0 := fun h => h24 (hq24Iff.mp h)
        simp only [carryN, isSubN, h0, h24, hne, ↓reduceIte, Nat.cast_zero, sub_zero, zero_mul, zero_add, one_mul]
  have body := step_let_bind (nm := "carry") (v := .field (carryN : F))
    (by rw [← hcarryF]; exact evalTo_add (evalTo_var (n := "carry_sub") rfl) (evalTo_var (n := "carry_norm") rfl)) body
  obtain ⟨heoF, body⟩ := step_assertEq (evalTo_var (n := "eo") rfl)
    (evalTo_add (evalTo_var (n := "e_trunc") rfl) (evalTo_var (n := "carry") rfl)) body
  obtain ⟨hfoF, body⟩ := step_assertEq (evalTo_var (n := "fo") rfl)
    (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "carry") rfl))
      (evalTo_sub (evalTo_var (n := "q_rnd") rfl)
        (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "is_sub_t") rfl)) (evalTo_lit 8388608)))) body
  obtain ⟨rfl, rfl⟩ := (evalTo_tuple evalArgsTo_nil) r h' body
  have hcarryLe : carryN ≤ 1 := by unfold carryN; split <;> split <;> omega
  have hqRndBnd : (et = 0 → qRndN ≤ 2 ^ 23) ∧ (et ≠ 0 → 2 ^ 23 ≤ qRndN ∧ qRndN ≤ 2 ^ 24) := by
    constructor <;> (intro h; simp only [h, ↓reduceIte] at hnorm; unfold qRndN; omega)
  have heoNat : eo = et + carryN := by
    have hf : (eo : F) = ((et + carryN : Nat) : F) := by push_cast; exact heoF
    exact natCast_inj (by omega) (by omega) hf
  have hfoNat : fo = if carryN = 1 then 0 else (if et = 0 then qRndN else qRndN - 2 ^ 23) := by
    by_cases hc : carryN = 1
    · simp only [hc, ↓reduceIte, Nat.cast_one, sub_self, zero_mul] at hfoF ⊢
      exact natCast_inj (by omega) (by decide) hfoF
    · have hc0 : carryN = 0 := by omega
      rw [hc0] at hfoF ⊢
      simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, Nat.cast_zero, sub_zero, one_mul] at hfoF ⊢
      by_cases h0 : et = 0
      · have hqb := hqRndBnd.1 h0
        simp only [h0, ↓reduceIte]
        simp only [isSubN, h0, ↓reduceIte, Nat.cast_one, sub_self, zero_mul, sub_zero] at hfoF
        exact natCast_inj (by omega) (by omega) hfoF
      · have hqb := hqRndBnd.2 h0
        simp only [h0, ↓reduceIte]
        simp only [isSubN, h0, ↓reduceIte, Nat.cast_zero, sub_zero, one_mul] at hfoF
        have hf : (fo : F) = ((qRndN - 2 ^ 23 : Nat) : F) := by
          rw [Nat.cast_sub hqb.1]; simpa using hfoF
        exact natCast_inj (by omega) (by omega) hf
  refine ⟨?_, rfl, rfl⟩
  rw [heoNat, hfoNat]
  exact fp32RoundRneRat_rightShift (E_trunc := et + isSubN) hsr hNpos het255
    (by simp [isSubN]; split <;> omega) (by omega) hnorm hdiv hremLt hg01 hr01 hs01 hbits

/-- **Exact `EvalFn` soundness of `Fp32Hinted::check_rne_1limb`**! -/
theorem check_rne_1limb_eval_sound {sr nVal eOff so eo fo : Nat}
    {r : SourceValue F} {h h' : Heap F}
    (hsr : sr < 2) (hNpos : 0 < nVal) (hNlt : nVal < 2 ^ 54)
    (heOffLo : 2 ≤ eOff) (heOffHi : eOff ≤ 508)
    (hsoLt : so < 2) (heoLt : eo < 256) (hfoLt : fo < 2 ^ 23) (zeroSign : Bool)
    (ev : EvalFn W "Fp32Hinted::check_rne_1limb"
      [.field (sr : F), .field (nVal : F), .field (eOff : F),
       .field (so : F), .field (eo : F), .field (fo : F)] h r h') :
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (nVal : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300)) zeroSign =
      fp32Pack so eo fo ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_rne_1limb (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_rne_1limb] at body
  have hmod := modulus_eq
  obtain ⟨hsoEqF, body⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sr") rfl) body
  have hsoEq : so = sr := natCast_inj (by omega) (by omega) hsoEqF
  subst hsoEq
  obtain ⟨hV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨keyV, hC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple
    (evalArgsTo_cons (evalTo_lit 2) (evalArgsTo_cons (evalTo_var (n := "sr") rfl)
    (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_var (n := "e_off") rfl)
      evalArgsTo_nil))))) keyV m0 hKey
  subst m0
  obtain ⟨modeF, eTruncF, qF, gF, rBitF, sTailF, remF, tailF, hVal8⟩ :=
    constant_typed_field_tuple8 (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
  rw [hVal8] at hM0
  have hpat8 : W.matchPattern [] h (.array [.bind "mode", .bind "e_trunc", .bind "q", .bind "g",
      .bind "r_bit", .bind "s_tail", .bind "rem", .bind "tail"])
      (.tuple [.field modeF, .field eTruncF, .field qF, .field gF,
               .field rBitF, .field sTailF, .field remF, .field tailF]) =
      .ok (some [("mode", .field modeF), ("e_trunc", .field eTruncF), ("q", .field qF),
        ("g", .field gF), ("r_bit", .field rBitF), ("s_tail", .field sTailF),
        ("rem", .field remF), ("tail", .field tailF)]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat8] at hM0; cases hM0
  obtain ⟨_, m1, bs1, hMatch, hM1, body⟩ := body.letValue_inv
  obtain ⟨inpM, mSc, bsSc, brSc, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatch
  obtain ⟨rfl, hmSc⟩ := evalTo_var (n := "mode") rfl inpM mSc hScrut; subst mSc
  have hres : fp32RoundRneRat ((if so = 1 then (-1 : ℚ) else 1) * (nVal : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300)) zeroSign =
      fp32Pack so eo fo ∧ m1 = h := by
    by_cases hm0 : modeF = 0
    · subst hm0
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨_, mR, bsR, hCR, hMR, hBr⟩ := hBr.letValue_inv
      obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
      obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "n_val") rfl)
        (evalArgsTo_cons (evalTo_var (n := "e_off") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
        (evalArgsTo_cons (evalTo_var (n := "fo") rfl) (evalArgsTo_cons (evalTo_var (n := "e_trunc") rfl)
        (evalArgsTo_cons (evalTo_var (n := "q") rfl) (evalArgsTo_cons (evalTo_var (n := "g") rfl)
        (evalArgsTo_cons (evalTo_var (n := "r_bit") rfl) (evalArgsTo_cons (evalTo_var (n := "s_tail") rfl)
        (evalArgsTo_cons (evalTo_var (n := "rem") rfl) (evalArgsTo_cons (evalTo_var (n := "tail") rfl)
          evalArgsTo_nil))))))))))) vsR mR' hAR
      subst mR'; simp only [instanceName_plain_some] at hFR
      obtain ⟨hEq, rfl, hmR⟩ := check_rne_right_eval_sound hsr hNpos hNlt heOffLo heOffHi heoLt hfoLt zeroSign hFR
      subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
      exact ⟨hEq, hm1⟩
    · have hne0 : ¬ ((0 : F) = modeF) := Ne.symm hm0
      by_cases hm1 : modeF = 1
      · subst hm1
        simp only [hne0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at hSel
        rcases hSel with ⟨rfl, rfl⟩
        -- Left-shift branch
        obtain ⟨_, mL0, bsL0, hCL0, hML0, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL0, mL0', hAL0, hFL0⟩ := hCL0.call_inv
        obtain ⟨rfl, hmL0'⟩ := (evalArgsTo_cons (evalTo_var (n := "e_trunc") rfl) evalArgsTo_nil) vsL0 mL0' hAL0
        subst mL0'; simp only [instanceName_plain_some] at hFL0
        obtain ⟨et, het256, rfl, rfl, hmL0⟩ := u8_from_field_eval_sound hFL0
        subst mL0; rw [matchPattern_wildcard] at hML0; cases hML0
        obtain ⟨hNot255, hBr⟩ := step_assertEq
          (evalTo_call (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "e_trunc") rfl) (evalTo_lit 255)) evalArgsTo_nil)
            (fun _ _ e => is_zero_eval_sound e)) (evalTo_lit 0) hBr
        have het255 : et < 255 := by
          by_contra hge; have heq : et = 255 := by omega
          subst heq; simp at hNot255
        have hetZeroIff : (et : F) = 0 ↔ et = 0 := natCast_eq_zero_iff (lt_trans het256 (by decide))
        set isSubN : Nat := if et = 0 then 1 else 0
        have hisSubLe : isSubN ≤ 1 := by unfold isSubN; split <;> omega
        have hisSubF : (if (et : F) = 0 then (1 : F) else 0) = (isSubN : F) := by
          by_cases h0 : et = 0 <;> simp [h0, isSubN, hetZeroIff]
        have hBr := step_let_bind (nm := "is_sub_t") (v := .field (isSubN : F))
          (by
            rw [← hisSubF]
            exact evalTo_call (evalArgsTo_cons (evalTo_var (n := "e_trunc") rfl) evalArgsTo_nil)
              (fun _ _ e => is_zero_eval_sound e)) hBr
        set eTruncOff : Nat := et + isSubN + 150
        have heTruncOffB : 151 ≤ eTruncOff ∧ eTruncOff ≤ 405 := by unfold eTruncOff isSubN; split <;> omega
        have hBr := step_let_bind (nm := "e_trunc_off") (v := .field (eTruncOff : F))
          (by have hc : (et : F) + (isSubN : F) + 150 = (eTruncOff : F) := by push_cast [eTruncOff]; ring
              rw [← hc]; exact evalTo_add (evalTo_add (evalTo_var (n := "e_trunc") rfl) (evalTo_var (n := "is_sub_t") rfl)) (evalTo_lit 150)) hBr
        have hBr := step_let_bind (nm := "lsh") (evalTo_sub (evalTo_var (n := "e_off") rfl) (evalTo_var (n := "e_trunc_off") rfl)) hBr
        obtain ⟨pV, mL1, bsL1, hCL1, hML1, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL1, mL1', hAL1, hFL1⟩ := hCL1.call_inv
        obtain ⟨rfl, hmL1'⟩ := (evalArgsTo_cons (evalTo_var (n := "lsh") rfl) evalArgsTo_nil) vsL1 mL1' hAL1
        subst mL1'; simp only [instanceName_plain_some] at hFL1
        obtain ⟨lsh, hlsh64, hlshF, rfl, hmL1⟩ := pow2_u6_eval_sound hFL1
        subst mL1; rw [matchPattern_bind] at hML1; cases hML1
        have hlshNat : eOff = eTruncOff + lsh := by
          have hf : ((eTruncOff + lsh : Nat) : F) = (eOff : F) := by push_cast; linear_combination -hlshF
          exact (natCast_inj (by omega) (by omega) hf).symm
        obtain ⟨_, mL2, bsL2, hCL2, hML2, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL2, mL2', hAL2, hFL2⟩ := hCL2.call_inv
        obtain ⟨rfl, hmL2'⟩ := (evalArgsTo_cons (evalTo_lit 1) (evalArgsTo_cons (evalTo_var (n := "lsh") rfl) evalArgsTo_nil)) vsL2 mL2' hAL2
        subst mL2'; simp only [instanceName_plain_some, hlshF] at hFL2
        obtain ⟨hlsh1, rfl, hmL2⟩ := check_le_u56_eval_sound (xn := 1) (by omega) (by omega) hFL2
        subst mL2; rw [matchPattern_wildcard] at hML2; cases hML2
        obtain ⟨_, mL3, bsL3, hCL3, hML3, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL3, mL3', hAL3, hFL3⟩ := hCL3.call_inv
        obtain ⟨rfl, hmL3'⟩ := (evalArgsTo_cons (evalTo_var (n := "lsh") rfl) (evalArgsTo_cons (evalTo_lit 23) evalArgsTo_nil)) vsL3 mL3' hAL3
        subst mL3'; simp only [instanceName_plain_some, hlshF] at hFL3
        obtain ⟨hlsh23, rfl, hmL3⟩ := check_le_u56_eval_sound (yn := 23) (by omega) (by omega) hFL3
        subst mL3; rw [matchPattern_wildcard] at hML3; cases hML3
        obtain ⟨nmV, mL4, bsL4, hCL4, hML4, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL4, mL4', hAL4, hFL4⟩ := hCL4.call_inv
        obtain ⟨rfl, hmL4'⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_lit 24) (evalTo_var (n := "lsh") rfl)) evalArgsTo_nil) vsL4 mL4' hAL4
        subst mL4'; simp only [instanceName_plain_some, hlshF] at hFL4
        have h24sub : (24 : F) - (lsh : F) = ((24 - lsh : Nat) : F) := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [h24sub] at hFL4
        obtain ⟨kn, hkn64, hknEq, rfl, hmL4⟩ := pow2_u6_eval_sound hFL4
        have hkn : kn = 24 - lsh := (natCast_inj (by omega) (by omega) hknEq).symm
        subst hkn; subst mL4; rw [matchPattern_bind] at hML4; cases hML4
        obtain ⟨_, mL5, bsL5, hCL5, hML5, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL5, mL5', hAL5, hFL5⟩ := hCL5.call_inv
        obtain ⟨rfl, hmL5'⟩ := (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_var (n := "n_max") rfl) evalArgsTo_nil)) vsL5 mL5' hAL5
        subst mL5'; simp only [instanceName_plain_some] at hFL5
        obtain ⟨hNltMax, rfl, hmL5⟩ := check_lt_u56_eval_sound (by omega) (Nat.pow_le_pow_right (by omega) (by omega)) hFL5
        subst mL5; rw [matchPattern_wildcard] at hML5; cases hML5
        obtain ⟨hqF, hBr⟩ := step_assertEq (evalTo_var (n := "q") rfl)
          (evalTo_mul (evalTo_var (n := "n_val") rfl) (evalTo_var (n := "p_l") rfl)) hBr
        set q : Nat := nVal * 2 ^ lsh
        have hqLt24 : q < 2 ^ 24 := by
          calc nVal * 2 ^ lsh < 2 ^ (24 - lsh) * 2 ^ lsh := Nat.mul_lt_mul_of_pos_right hNltMax (Nat.two_pow_pos lsh)
            _ = 2 ^ 24 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hqEqF : qF = (q : F) := by simp only [q, Nat.cast_mul]; exact hqF
        have hBr := step_let_bind (nm := "q_off")
          (evalTo_sub (evalTo_var (n := "q") rfl) (evalTo_mul (evalTo_sub (evalTo_lit 1) (evalTo_var (n := "is_sub_t") rfl)) (evalTo_lit 8388608))) hBr
        obtain ⟨_, mL6, bsL6, hCL6, hML6, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL6, mL6', hAL6, hFL6⟩ := hCL6.call_inv
        obtain ⟨rfl, hmL6'⟩ := (evalArgsTo_cons (evalTo_var (n := "q_off") rfl) evalArgsTo_nil) vsL6 mL6' hAL6
        subst mL6'; simp only [instanceName_plain_some] at hFL6
        obtain ⟨qOff, hqOff56, hqOffEq, rfl, hmL6⟩ := check_u56_eval_sound hFL6
        subst mL6; rw [matchPattern_wildcard] at hML6; cases hML6
        obtain ⟨_, mL7, bsL7, hCL7, hML7, hBr⟩ := hBr.letValue_inv
        obtain ⟨vsL7, mL7', hAL7, hFL7⟩ := hCL7.call_inv
        obtain ⟨rfl, hmL7'⟩ := (evalArgsTo_cons (evalTo_var (n := "q_off") rfl) (evalArgsTo_cons (evalTo_lit 8388608) evalArgsTo_nil)) vsL7 mL7' hAL7
        subst mL7'; simp only [instanceName_plain_some, hqOffEq] at hFL7
        obtain ⟨hqOff23, rfl, hmL7⟩ := check_lt_u56_eval_sound (yn := 8388608) hqOff56 (by omega) hFL7
        subst mL7; rw [matchPattern_wildcard] at hML7; cases hML7
        obtain ⟨_, hBr⟩ := step_assertEq (evalTo_var (n := "g") rfl) (evalTo_lit 0) hBr
        obtain ⟨_, hBr⟩ := step_assertEq (evalTo_var (n := "r_bit") rfl) (evalTo_lit 0) hBr
        obtain ⟨_, hBr⟩ := step_assertEq (evalTo_var (n := "s_tail") rfl) (evalTo_lit 0) hBr
        obtain ⟨heoF, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "e_trunc") rfl) hBr
        obtain ⟨hfoF, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "q_off") rfl) hBr
        obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
        have heoEq : eo = et := natCast_inj (by omega) (by omega) heoF
        have hfoEq : fo = qOff := natCast_inj (by omega) (by omega) (hfoF.trans hqOffEq)
        have hnorm : if et = 0 then q < 2 ^ 23 else 2 ^ 23 ≤ q ∧ q < 2 ^ 24 := by
          rw [hqEqF] at hqOffEq
          by_cases h0 : et = 0
          · simp only [h0, ↓reduceIte]
            have h1 : (q : F) = (qOff : F) := by simpa [isSubN, h0] using hqOffEq
            have := natCast_inj (by omega) (by omega) h1; omega
          · simp only [h0, ↓reduceIte]
            have h1 : (q : F) = ((2 ^ 23 + qOff : Nat) : F) := by
              have hsub0 : isSubN = 0 := by simp [isSubN, h0]
              rw [hsub0] at hqOffEq; push_cast; linear_combination hqOffEq
            have := natCast_inj (by omega) (by omega) h1; omega
        have hfoVal : qOff = if et = 0 then q else q - 2 ^ 23 := by
          rw [hqEqF] at hqOffEq
          by_cases h0 : et = 0
          · simp only [h0, ↓reduceIte]
            have h1 : (q : F) = (qOff : F) := by simpa [isSubN, h0] using hqOffEq
            exact (natCast_inj (by omega) (by omega) h1).symm
          · simp only [h0, ↓reduceIte]
            have h1 : (q : F) = ((2 ^ 23 + qOff : Nat) : F) := by
              have hsub0 : isSubN = 0 := by simp [isSubN, h0]
              rw [hsub0] at hqOffEq; push_cast; linear_combination hqOffEq
            have := natCast_inj (by omega) (by omega) h1; omega
        refine ⟨?_, hm1⟩
        rw [heoEq, hfoEq, hfoVal]
        exact fp32RoundRneRat_leftShift (E_trunc := et + isSubN) hsoLt hNpos het255
          (by simp [isSubN]; split <;> omega) (by omega) rfl hnorm
      · have hne1 : ¬ ((1 : F) = modeF) := Ne.symm hm1
        by_cases hm2 : modeF = 2
        · subst hm2
          simp only [hne0, hne1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSel
          rcases hSel with ⟨rfl, rfl⟩
          obtain ⟨_, mU, bsU, hCU, hMU, hBr⟩ := hBr.letValue_inv
          obtain ⟨vsU, mU', hAU, hFU⟩ := hCU.call_inv
          obtain ⟨rfl, hmU'⟩ := (evalArgsTo_cons (evalTo_var (n := "e_off") rfl) (evalArgsTo_cons (evalTo_lit 96) evalArgsTo_nil)) vsU mU' hAU
          subst mU'; simp only [instanceName_plain_some] at hFU
          obtain ⟨he96, rfl, hmU⟩ := check_le_u56_eval_sound (yn := 96) (by omega) (by omega) hFU
          subst mU; rw [matchPattern_wildcard] at hMU; cases hMU
          obtain ⟨heo0, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 0) hBr
          obtain ⟨hfo0, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBr
          obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
          have heoEq : eo = 0 := natCast_inj (by omega) (by decide) heo0
          have hfoEq : fo = 0 := natCast_inj (by omega) (by decide) hfo0
          rw [heoEq, hfoEq]
          exact ⟨fp32RoundRneRat_deepUnderflow hsoLt hNpos hNlt (by omega), hm1⟩
        · have hne2 : ¬ ((2 : F) = modeF) := Ne.symm hm2
          by_cases hm3 : modeF = 3
          · subst hm3
            simp only [hne0, hne1, hne2, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
              ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
              Option.some.injEq, Prod.mk.injEq] at hSel
            rcases hSel with ⟨rfl, rfl⟩
            obtain ⟨_, mO, bsO, hCO, hMO, hBr⟩ := hBr.letValue_inv
            obtain ⟨vsO, mO', hAO, hFO⟩ := hCO.call_inv
            obtain ⟨rfl, hmO'⟩ := (evalArgsTo_cons (evalTo_lit 428) (evalArgsTo_cons (evalTo_var (n := "e_off") rfl) evalArgsTo_nil)) vsO mO' hAO
            subst mO'; simp only [instanceName_plain_some] at hFO
            obtain ⟨he428, rfl, hmO⟩ := check_le_u56_eval_sound (xn := 428) (by omega) (by omega) hFO
            subst mO; rw [matchPattern_wildcard] at hMO; cases hMO
            obtain ⟨heo255, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 255) hBr
            obtain ⟨hfo0, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBr
            obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
            have heoEq : eo = 255 := natCast_inj (by omega) (by decide) heo255
            have hfoEq : fo = 0 := natCast_inj (by omega) (by decide) hfo0
            rw [heoEq, hfoEq]
            have hge128 : (2 : ℚ) ^ (128 : Int) ≤ (nVal : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300) := by
              have hN1 : (1 : ℚ) ≤ (nVal : ℚ) := by exact_mod_cast hNpos
              have hP : (2 : ℚ) ^ (128 : Int) ≤ (2 : ℚ) ^ ((eOff : Int) - 300) := zpow_le_zpow_right₀ (by norm_num) (by omega)
              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (128 : Int)]
            exact ⟨fp32RoundRneRat_hugeOverflow hsoLt hge128, hm1⟩
          · have hne3 : ¬ ((3 : F) = modeF) := Ne.symm hm3
            by_cases hm4 : modeF = 4
            · subst hm4
              simp only [hne0, hne1, hne2, hne3, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                Option.some.injEq, Prod.mk.injEq] at hSel
              rcases hSel with ⟨rfl, rfl⟩
              have hBr := step_let_bind (nm := "k") (evalTo_sub (evalTo_lit 428) (evalTo_var (n := "e_off") rfl)) hBr
              obtain ⟨tV, mO1, bsO1, hCO1, hMO1, hBr⟩ := hBr.letValue_inv
              obtain ⟨vsO1, mO1', hAO1, hFO1⟩ := hCO1.call_inv
              obtain ⟨rfl, hmO1'⟩ := (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil) vsO1 mO1' hAO1
              subst mO1'; simp only [instanceName_plain_some] at hFO1
              obtain ⟨k, hk64, hkF, rfl, hmO1⟩ := pow2_u6_eval_sound hFO1
              subst mO1; rw [matchPattern_bind] at hMO1; cases hMO1
              have hkNat : eOff + k = 428 := by
                have hf : ((eOff + k : Nat) : F) = (428 : F) := by push_cast; linear_combination -hkF
                exact natCast_inj (by omega) (by decide) hf
              obtain ⟨_, mO2, bsO2, hCO2, hMO2, hBr⟩ := hBr.letValue_inv
              obtain ⟨vsO2, mO2', hAO2, hFO2⟩ := hCO2.call_inv
              obtain ⟨rfl, hmO2'⟩ := (evalArgsTo_cons (evalTo_lit 1) (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil)) vsO2 mO2' hAO2
              subst mO2'; simp only [instanceName_plain_some, hkF] at hFO2
              obtain ⟨hk1, rfl, hmO2⟩ := check_le_u56_eval_sound (xn := 1) (by omega) (by omega) hFO2
              subst mO2; rw [matchPattern_wildcard] at hMO2; cases hMO2
              obtain ⟨_, mO3, bsO3, hCO3, hMO3, hBr⟩ := hBr.letValue_inv
              obtain ⟨vsO3, mO3', hAO3, hFO3⟩ := hCO3.call_inv
              obtain ⟨rfl, hmO3'⟩ := (evalArgsTo_cons (evalTo_var (n := "k") rfl) (evalArgsTo_cons (evalTo_lit 53) evalArgsTo_nil)) vsO3 mO3' hAO3
              subst mO3'; simp only [instanceName_plain_some, hkF] at hFO3
              obtain ⟨hk53, rfl, hmO3⟩ := check_le_u56_eval_sound (yn := 53) (by omega) (by omega) hFO3
              subst mO3; rw [matchPattern_wildcard] at hMO3; cases hMO3
              obtain ⟨_, mO4, bsO4, hCO4, hMO4, hBr⟩ := hBr.letValue_inv
              obtain ⟨vsO4, mO4', hAO4, hFO4⟩ := hCO4.call_inv
              obtain ⟨rfl, hmO4'⟩ := (evalArgsTo_cons (evalTo_var (n := "thresh") rfl) (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) evalArgsTo_nil)) vsO4 mO4' hAO4
              subst mO4'; simp only [instanceName_plain_some] at hFO4
              obtain ⟨hNge, rfl, hmO4⟩ := check_le_u56_eval_sound (Nat.pow_le_pow_right (by omega) (by omega)) (by omega) hFO4
              subst mO4; rw [matchPattern_wildcard] at hMO4; cases hMO4
              obtain ⟨heo255, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 255) hBr
              obtain ⟨hfo0, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBr
              obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
              have heoEq : eo = 255 := natCast_inj (by omega) (by decide) heo255
              have hfoEq : fo = 0 := natCast_inj (by omega) (by decide) hfo0
              rw [heoEq, hfoEq]
              have hge128 : (2 : ℚ) ^ (128 : Int) ≤ (nVal : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300) := by
                have hNgeQ : ((2 ^ k : Nat) : ℚ) ≤ (nVal : ℚ) := by exact_mod_cast hNge
                have h1 : ((2 ^ k : Nat) : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300) = (2 : ℚ) ^ (128 : Int) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
                  congr 1; omega
                have hpos : (0 : ℚ) < (2 : ℚ) ^ ((eOff : Int) - 300) := zpow_pos (by norm_num) _
                nlinarith
              exact ⟨fp32RoundRneRat_hugeOverflow hsoLt hge128, hm1⟩
            · have hne4 : ¬ ((4 : F) = modeF) := Ne.symm hm4
              simp only [hne0, hne1, hne2, hne3, hne4, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                Option.some.injEq, Prod.mk.injEq] at hSel
              rcases hSel with ⟨rfl, rfl⟩
              obtain ⟨h01, _⟩ := step_assertEq (evalTo_lit 0) (evalTo_lit 1) hBr
              exact absurd h01 (by decide)
  obtain ⟨hEq, rfl⟩ := hres
  rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := (evalTo_tuple evalArgsTo_nil) r h' body
  exact ⟨hEq, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `Fp32Hinted::check_opp_sign_1limb`. -/
private theorem check_opp_sign_1limb_eval_sound {sa aVal sb bVal eOff so eo fo : Nat} {negDF : F}
    {r : SourceValue F} {h h' : Heap F}
    (hsa : sa < 2) (hsb : sb < 2) (hopp : sa ≠ sb)
    (haPos : 0 < aVal) (haLt : aVal < 2 ^ 54) (hbPos : 0 < bVal) (hbLt : bVal < 2 ^ 54)
    (heOffLo : 2 ≤ eOff) (heOffHi : eOff ≤ 508)
    (hsoLt : so < 2) (heoLt : eo < 256) (hfoLt : fo < 2 ^ 23) (zeroSign : Bool)
    (hCancelZeroSign : aVal = bVal → zeroSign = false)
    (ev : EvalFn W "Fp32Hinted::check_opp_sign_1limb"
      [.field (sa : F), .field (aVal : F), .field (sb : F), .field (bVal : F),
       .field (eOff : F), .field negDF, .field (so : F), .field (eo : F), .field (fo : F)] h r h') :
    let x : ℚ := ((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
                  (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300)
    fp32RoundRneRat x zeroSign = fp32Pack so eo fo ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_opp_sign_1limb (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.check_opp_sign_1limb] at body
  obtain ⟨_, m1, bs1, hMatch, hM1, body⟩ := body.letValue_inv
  obtain ⟨inpM, mSc, bsSc, brSc, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatch
  obtain ⟨rfl, hmSc⟩ := (evalTo_sub (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "b_val") rfl)) inpM mSc hScrut
  subst mSc
  have hmod := modulus_eq
  have habIff : (aVal : F) - (bVal : F) = 0 ↔ aVal = bVal := by
    rw [sub_eq_zero]; exact ⟨fun h => natCast_inj (by omega) (by omega) h, fun h => by subst h; rfl⟩
  have hres : fp32RoundRneRat (((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
      (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300)) zeroSign =
      fp32Pack so eo fo ∧ m1 = h := by
    by_cases hab : aVal = bVal
    · have h0F : (aVal : F) - (bVal : F) = 0 := habIff.mpr hab
      simp only [h0F, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨hso0, hBr⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_lit 0) hBr
      obtain ⟨heo0, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 0) hBr
      obtain ⟨hfo0, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBr
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
      have hsoE : so = 0 := natCast_inj (by omega) (by decide) hso0
      have heoE : eo = 0 := natCast_inj (by omega) (by decide) heo0
      have hfoE : fo = 0 := natCast_inj (by omega) (by decide) hfo0
      have hx0 : ((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
          (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300) = 0 := by
        rw [hab]
        rcases (by omega : sa = 0 ∨ sa = 1) with rfl | rfl <;>
          rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl <;> simp_all
      rw [hx0, hCancelZeroSign hab, hsoE, heoE, hfoE]
      exact ⟨by unfold fp32RoundRneRat; simp, hm1⟩
    · have hne0 : ¬ ((0 : F) = (aVal : F) - (bVal : F)) := fun h => hab (habIff.mp h.symm)
      simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨hndB, hBr⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "neg_d") rfl)
        (evalTo_sub (evalTo_var (n := "neg_d") rfl) (evalTo_lit 1))) (evalTo_lit 0) hBr
      obtain ⟨_, m2, bs2, hM2, hP2, hBr⟩ := hBr.letValue_inv
      obtain ⟨inp2, mSc2, bsSc2, brSc2, hSc2, hSel2, hBr2⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hM2
      obtain ⟨rfl, hmSc2⟩ := evalTo_var (n := "neg_d") rfl inp2 mSc2 hSc2; subst mSc2
      have hres2 : fp32RoundRneRat (((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
          (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300)) zeroSign =
          fp32Pack so eo fo ∧ m2 = h := by
        rcases bool_of_mul_sub_one hndB with rfl | rfl
        · simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSel2
          rcases hSel2 with ⟨rfl, rfl⟩
          have hBr2 := step_let_bind (nm := "n_val") (evalTo_sub (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "b_val") rfl)) hBr2
          obtain ⟨_, mA1, _, hCA1, hMA1, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA1, mA1', hAA1, hFA1⟩ := hCA1.call_inv
          obtain ⟨rfl, hmA1'⟩ := (evalArgsTo_cons (evalTo_lit 1) (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) evalArgsTo_nil)) vsA1 mA1' hAA1
          subst mA1'; simp only [instanceName_plain_some] at hFA1
          -- `check_le_u56(1, a_val - b_val)` checks `a_val - b_val - 1 < 2^56`, and next `check_lt_u56(n_val, 2^54)` checks `n_val < 2^54`!
          have bodyC := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hFA1
          dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC
          obtain ⟨vsC, mC, hAC, hFC⟩ := bodyC.call_inv
          obtain ⟨rfl, hmC⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsC mC hAC
          subst mC; simp only [instanceName_plain_some] at hFC
          obtain ⟨d1, hd1, hd1Eq, rfl, hmA1⟩ := check_u56_eval_sound hFC
          subst mA1; rw [matchPattern_wildcard] at hMA1; cases hMA1
          have hgt : bVal < aVal ∧ d1 + 1 = aVal - bVal := by
            have hf : ((bVal + 1 + d1 : Nat) : F) = (aVal : F) := by push_cast; linear_combination -hd1Eq
            have hn := natCast_inj (by omega) (by omega) hf; omega
          have hnF : (aVal : F) - (bVal : F) = ((aVal - bVal : Nat) : F) := by rw [Nat.cast_sub (by omega)]
          obtain ⟨_, mA2, _, hCA2, hMA2, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA2, mA2', hAA2, hFA2⟩ := hCA2.call_inv
          obtain ⟨rfl, hmA2'⟩ := (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_lit 18014398509481984) evalArgsTo_nil)) vsA2 mA2' hAA2
          subst mA2'; simp only [instanceName_plain_some, hnF] at hFA2
          obtain ⟨hNlt, rfl, hmA2⟩ := check_lt_u56_eval_sound (yn := 2 ^ 54) (by omega) (by omega) hFA2
          subst mA2; rw [matchPattern_wildcard] at hMA2; cases hMA2
          obtain ⟨_, mA3, _, hCA3, hMA3, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA3, mA3', hAA3, hFA3⟩ := hCA3.call_inv
          obtain ⟨rfl, hmA3'⟩ := (evalArgsTo_cons (evalTo_var (n := "sa") rfl)
            (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_var (n := "e_off") rfl)
            (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
            (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsA3 mA3' hAA3
          subst mA3'; simp only [instanceName_plain_some, hnF] at hFA3
          obtain ⟨hRnd, rfl, hmA3⟩ := check_rne_1limb_eval_sound hsa (by omega) hNlt heOffLo heOffHi hsoLt heoLt hfoLt zeroSign hFA3
          subst mA3; rw [matchPattern_wildcard] at hMA3; cases hMA3
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBr2
          have hxEq : ((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
              (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300) =
              (if sa = 1 then (-1 : ℚ) else 1) * ((aVal - bVal : Nat) : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300) := by
            rw [Nat.cast_sub (by omega)]
            rcases (by omega : sa = 0 ∨ sa = 1) with rfl | rfl <;>
              rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl
            · exact absurd rfl hopp
            · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]; ring
            · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]; ring
            · exact absurd rfl hopp
          rw [hxEq]; exact ⟨hRnd, hm2⟩
        · have hne1 : ¬ ((0 : F) = 1) := by decide
          simp only [hne1, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSel2
          rcases hSel2 with ⟨rfl, rfl⟩
          have hBr2 := step_let_bind (nm := "n_val") (evalTo_sub (evalTo_var (n := "b_val") rfl) (evalTo_var (n := "a_val") rfl)) hBr2
          obtain ⟨_, mA1, _, hCA1, hMA1, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA1, mA1', hAA1, hFA1⟩ := hCA1.call_inv
          obtain ⟨rfl, hmA1'⟩ := (evalArgsTo_cons (evalTo_lit 1) (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) evalArgsTo_nil)) vsA1 mA1' hAA1
          subst mA1'; simp only [instanceName_plain_some] at hFA1
          have bodyC := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hFA1
          dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC
          obtain ⟨vsC, mC, hAC, hFC⟩ := bodyC.call_inv
          obtain ⟨rfl, hmC⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsC mC hAC
          subst mC; simp only [instanceName_plain_some] at hFC
          obtain ⟨d1, hd1, hd1Eq, rfl, hmA1⟩ := check_u56_eval_sound hFC
          subst mA1; rw [matchPattern_wildcard] at hMA1; cases hMA1
          have hgt : aVal < bVal ∧ d1 + 1 = bVal - aVal := by
            have hf : ((aVal + 1 + d1 : Nat) : F) = (bVal : F) := by push_cast; linear_combination -hd1Eq
            have hn := natCast_inj (by omega) (by omega) hf; omega
          have hnF : (bVal : F) - (aVal : F) = ((bVal - aVal : Nat) : F) := by rw [Nat.cast_sub (by omega)]
          obtain ⟨_, mA2, _, hCA2, hMA2, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA2, mA2', hAA2, hFA2⟩ := hCA2.call_inv
          obtain ⟨rfl, hmA2'⟩ := (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_lit 18014398509481984) evalArgsTo_nil)) vsA2 mA2' hAA2
          subst mA2'; simp only [instanceName_plain_some, hnF] at hFA2
          obtain ⟨hNlt, rfl, hmA2⟩ := check_lt_u56_eval_sound (yn := 2 ^ 54) (by omega) (by omega) hFA2
          subst mA2; rw [matchPattern_wildcard] at hMA2; cases hMA2
          obtain ⟨_, mA3, _, hCA3, hMA3, hBr2⟩ := hBr2.letValue_inv
          obtain ⟨vsA3, mA3', hAA3, hFA3⟩ := hCA3.call_inv
          obtain ⟨rfl, hmA3'⟩ := (evalArgsTo_cons (evalTo_var (n := "sb") rfl)
            (evalArgsTo_cons (evalTo_var (n := "n_val") rfl) (evalArgsTo_cons (evalTo_var (n := "e_off") rfl)
            (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
            (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsA3 mA3' hAA3
          subst mA3'; simp only [instanceName_plain_some, hnF] at hFA3
          obtain ⟨hRnd, rfl, hmA3⟩ := check_rne_1limb_eval_sound hsb (by omega) hNlt heOffLo heOffHi hsoLt heoLt hfoLt zeroSign hFA3
          subst mA3; rw [matchPattern_wildcard] at hMA3; cases hMA3
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBr2
          have hxEq : ((if sa = 1 then (-1 : ℚ) else 1) * (aVal : ℚ) +
              (if sb = 1 then (-1 : ℚ) else 1) * (bVal : ℚ)) * (2 : ℚ) ^ ((eOff : Int) - 300) =
              (if sb = 1 then (-1 : ℚ) else 1) * ((bVal - aVal : Nat) : ℚ) * (2 : ℚ) ^ ((eOff : Int) - 300) := by
            rw [Nat.cast_sub (by omega)]
            rcases (by omega : sa = 0 ∨ sa = 1) with rfl | rfl <;>
              rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl
            · exact absurd rfl hopp
            · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]; ring
            · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]; ring
            · exact absurd rfl hopp
          rw [hxEq]; exact ⟨hRnd, hm2⟩
      obtain ⟨hEq, rfl⟩ := hres2
      rw [matchPattern_wildcard] at hP2; cases hP2
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
      exact ⟨hEq, hm1⟩
  obtain ⟨hEq, rfl⟩ := hres
  rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := (evalTo_tuple evalArgsTo_nil) r h' body
  exact ⟨hEq, rfl, rfl⟩

/-! ## Section 6: Exact `EvalFn` Soundness for `mul`, `add`, and `fma` -/

private theorem step_unpack_array7 {locs : Environment F Nat}
    {sn en frn mn esn zn f255n varName : String} {wF : F} {rest : Generic.Expr F}
    {r : SourceValue F} {h h' : Heap F}
    (hvar : locs.find? (·.1 == varName) = some (varName, .field wF))
    (ev : EvalExpr W [] locs
      (.letValue (.array [.bind sn, .bind en, .bind frn, .bind mn, .bind esn, .bind zn, .bind f255n])
        (.call "Fp32Hinted::unpack_fp32" (some []) [.var varName]) rest) h r h') :
    ∃ w : UInt32, wF = (w.toNat : F) ∧
      EvalExpr W []
        ((sn, .field (fp32Sign w : F)) :: (en, .field (fp32ExpField w : F)) ::
         (frn, .field (fp32Frac w : F)) :: (mn, .field (fp32Sig w : F)) ::
         (esn, .field ((fp32ExpField w + if fp32ExpField w = 0 then 1 else 0 : Nat) : F)) ::
         (zn, .field (if isZero32 w then 1 else 0)) ::
         (f255n, .field (if fp32ExpField w = 255 then 1 else 0)) :: locs)
        rest h r h' := by
  obtain ⟨v, m, bs, hC, hM, bdy⟩ := ev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨rfl, hm'⟩ := (evalArgsTo_cons (evalTo_var hvar) evalArgsTo_nil) vs m' hA
  subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨w, hw, rfl, hm⟩ := unpack_fp32_eval_sound hF
  subst m
  have hpat : W.matchPattern [] h
      (.array [.bind sn, .bind en, .bind frn, .bind mn, .bind esn, .bind zn, .bind f255n])
      (.tuple [.field (fp32Sign w : F), .field (fp32ExpField w : F), .field (fp32Frac w : F),
        .field (fp32Sig w : F), .field ((fp32ExpField w + if fp32ExpField w = 0 then 1 else 0 : Nat) : F),
        .field (if isZero32 w then 1 else 0), .field (if fp32ExpField w = 255 then 1 else 0)]) =
      .ok (some [(sn, .field (fp32Sign w : F)), (en, .field (fp32ExpField w : F)),
        (frn, .field (fp32Frac w : F)), (mn, .field (fp32Sig w : F)),
        (esn, .field ((fp32ExpField w + if fp32ExpField w = 0 then 1 else 0 : Nat) : F)),
        (zn, .field (if isZero32 w then 1 else 0)),
        (f255n, .field (if fp32ExpField w = 255 then 1 else 0))]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith]
  rw [hpat] at hM; cases hM
  exact ⟨w, hw, bdy⟩

private theorem step_unpack_wild {locs : Environment F Nat}
    {p0 p1 p2 p3 p4 p5 p6 : Generic.Pattern F} {varName : String} {wF : F} {rest : Generic.Expr F}
    {r : SourceValue F} {h h' : Heap F}
    (hvar : locs.find? (·.1 == varName) = some (varName, .field wF))
    (ev : EvalExpr W [] locs
      (.letValue (.array [p0, p1, p2, p3, p4, p5, p6])
        (.call "Fp32Hinted::unpack_fp32" (some []) [.var varName]) rest) h r h') :
    ∃ (w : UInt32) (bs : Environment F Nat), wF = (w.toNat : F) ∧
      W.matchPattern [] h (.array [p0, p1, p2, p3, p4, p5, p6])
        (.tuple [.field (fp32Sign w : F), .field (fp32ExpField w : F), .field (fp32Frac w : F),
          .field (fp32Sig w : F), .field ((fp32ExpField w + if fp32ExpField w = 0 then 1 else 0 : Nat) : F),
          .field (if isZero32 w then 1 else 0), .field (if fp32ExpField w = 255 then 1 else 0)]) =
        .ok (some bs) ∧
      EvalExpr W [] (bs ++ locs) rest h r h' := by
  obtain ⟨v, m, bs, hC, hM, bdy⟩ := ev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨rfl, hm'⟩ := (evalArgsTo_cons (evalTo_var hvar) evalArgsTo_nil) vs m' hA
  subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨w, hw, rfl, hm⟩ := unpack_fp32_eval_sound hF
  subst m
  exact ⟨w, bs, hw, hM, bdy⟩

private theorem xor_bit_field {a b : Nat} (ha : a < 2) (hb : b < 2) :
    (a : F) + (b : F) - 2 * (a : F) * (b : F) = ((if a != b then 1 else 0 : Nat) : F) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · simp
  · simp
  · norm_num

private theorem eq_bit_field {a b : Nat} (ha : a < 2) (hb : b < 2) :
    1 - ((a : F) + (b : F) - 2 * (a : F) * (b : F)) = ((if a = b then 1 else 0 : Nat) : F) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · simp
  · simp
  · norm_num

private theorem exp_of_shifted {w : UInt32} (_hfin : isFinite32 w) :
    ((fp32ExpField w + if fp32ExpField w = 0 then 1 else 0 : Nat) : Int) - 150 = fp32Exp w := by
  unfold fp32Exp; split <;> omega

private theorem expShifted_bounds {w : UInt32} (hfin : isFinite32 w) :
    1 ≤ fp32ExpField w + (if fp32ExpField w = 0 then 1 else 0) ∧
    fp32ExpField w + (if fp32ExpField w = 0 then 1 else 0) ≤ 254 := by
  unfold isFinite32 at hfin; split <;> omega

private theorem matchPattern_array7_ab {h : Heap F} (sn mn esn zn f255n : String)
    (v0 v1 v2 v3 v4 v5 v6 : SourceValue F) :
    W.matchPattern [] h
      (.array [.bind sn, .wildcard, .wildcard, .bind mn, .bind esn, .bind zn, .bind f255n])
      (.tuple [v0, v1, v2, v3, v4, v5, v6]) =
    .ok (some [(sn, v0), (mn, v3), (esn, v4), (zn, v5), (f255n, v6)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith]

private theorem matchPattern_array7_out {h : Heap F} (so eo fo o255 : String)
    (v0 v1 v2 v3 v4 v5 v6 : SourceValue F) :
    W.matchPattern [] h
      (.array [.bind so, .bind eo, .bind fo, .wildcard, .wildcard, .wildcard, .bind o255])
      (.tuple [v0, v1, v2, v3, v4, v5, v6]) =
    .ok (some [(so, v0), (eo, v1), (fo, v2), (o255, v6)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith]

private theorem matchPattern_array8_bind {h : Heap F} (n0 n1 n2 n3 n4 n5 n6 n7 : String)
    (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    W.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
    .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith]

/-- **Exact `EvalFn` soundness of `Fp32Hinted::verify_fp32_mul`**:
enforces `a, b` are finite non-NaN binary32 words and `out = fp32MulRneSpec a b` bit-for-bit! -/
theorem verify_fp32_mul_eval_sound {xa xb xout : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::verify_fp32_mul" [.field xa, .field xb, .field xout] h r h') :
    ∃ a b out : UInt32,
      isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xout = (out.toNat : F) ∧
      out = fp32MulRneSpec a b ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_fp32_mul (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.verify_fp32_mul] at body
  obtain ⟨a, bsA, rfl, hMA, body⟩ := step_unpack_wild (varName := "a") rfl body
  rw [matchPattern_array7_ab] at hMA; cases hMA
  obtain ⟨b, bsB, rfl, hMB, body⟩ := step_unpack_wild (varName := "b") rfl body
  rw [matchPattern_array7_ab] at hMB; cases hMB
  obtain ⟨out, bsO, rfl, hMO, body⟩ := step_unpack_wild (varName := "out") rfl body
  rw [matchPattern_array7_out] at hMO; cases hMO
  obtain ⟨ha255, body⟩ := step_assertEq (evalTo_var (n := "a255") rfl) (evalTo_lit 0) body
  obtain ⟨hb255, body⟩ := step_assertEq (evalTo_var (n := "b255") rfl) (evalTo_lit 0) body
  obtain ⟨hoNaN, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "o255") rfl) (evalTo_var (n := "fo") rfl)) (evalTo_lit 0) body
  have haFin : isFinite32 a := by
    unfold isFinite32; have := fp32ExpField_lt a
    by_contra hge; have heq : fp32ExpField a = 255 := by omega
    simp [heq] at ha255
  have hbFin : isFinite32 b := by
    unfold isFinite32; have := fp32ExpField_lt b
    by_contra hge; have heq : fp32ExpField b = 255 := by omega
    simp [heq] at hb255
  have hoNonNaN : isNonNaN32 out := by
    intro h255; simp [h255] at hoNaN
    exact natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hoNaN
  set srN : Nat := if fp32Sign a != fp32Sign b then 1 else 0
  have hsrF : (fp32Sign a : F) + (fp32Sign b : F) - 2 * (fp32Sign a : F) * (fp32Sign b : F) = (srN : F) :=
    xor_bit_field (fp32Sign_lt a) (fp32Sign_lt b)
  have body := step_let_bind (nm := "sr") (v := .field (srN : F))
    (by
      rw [← hsrF]
      exact evalTo_sub (evalTo_add (evalTo_var (n := "sa") rfl) (evalTo_var (n := "sb") rfl))
        (evalTo_mul (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "sa") rfl)) (evalTo_var (n := "sb") rfl))) body
  set zpF : F := (if isZero32 a then 1 else 0) + (if isZero32 b then 1 else 0) -
      (if isZero32 a then 1 else 0) * (if isZero32 b then 1 else 0)
  have body := step_let_bind (nm := "z_prod") (v := .field zpF)
    (evalTo_sub (evalTo_add (evalTo_var (n := "za") rfl) (evalTo_var (n := "zb") rfl))
      (evalTo_mul (evalTo_var (n := "za") rfl) (evalTo_var (n := "zb") rfl))) body
  obtain ⟨_, m1, bs1, hMatch, hM1, body⟩ := body.letValue_inv
  obtain ⟨inpM, mSc, bsSc, brSc, hScrut, hSel, hBr⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatch
  obtain ⟨rfl, hmSc⟩ := evalTo_var (n := "z_prod") rfl inpM mSc hScrut; subst mSc
  have houtEq : out = fp32MulRneSpec a b ∧ m1 = h := by
    by_cases hzp : isZero32 a ∨ isZero32 b
    · have hzp1 : zpF = 1 := by
        rcases hzp with h0 | h0 <;> by_cases hother : isZero32 b <;> by_cases hother2 : isZero32 a <;>
          simp [zpF, h0, hother, hother2]
      have hne0 : ¬ ((0 : F) = zpF) := by rw [hzp1]; decide
      simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨hso, hBr⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sr") rfl) hBr
      obtain ⟨heo, hBr⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 0) hBr
      obtain ⟨hfo, hBr⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBr
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
      have hsoE : fp32Sign out = srN := natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (by unfold srN; split <;> decide) hso
      have heoE : fp32ExpField out = 0 := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (by decide) heo
      have hfoE : fp32Frac out = 0 := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hfo
      have hmul0 : fp32ToRat a * fp32ToRat b = 0 := by
        rcases hzp with ha0 | hb0
        · rw [(fp32ToRat_eq_zero_iff a).mpr ha0, zero_mul]
        · rw [(fp32ToRat_eq_zero_iff b).mpr hb0, mul_zero]
      refine ⟨?_, hm1⟩
      unfold fp32MulRneSpec fp32RoundRneRat
      rw [hmul0, ite_true_of rfl]
      exact fp32_eq_pack hsoE heoE hfoE
    · have hza : ¬ isZero32 a := fun h => hzp (Or.inl h)
      have hzb : ¬ isZero32 b := fun h => hzp (Or.inr h)
      have hzp0 : zpF = 0 := by simp [zpF, hza, hzb]
      simp only [hzp0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSel
      rcases hSel with ⟨rfl, rfl⟩
      obtain ⟨_, mR, bsR, hCR, hMR, hBr⟩ := hBr.letValue_inv
      obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
      obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sr") rfl)
        (evalArgsTo_cons (evalTo_mul (evalTo_var (n := "ma") rfl) (evalTo_var (n := "mb") rfl))
        (evalArgsTo_cons (evalTo_add (evalTo_var (n := "ea_s") rfl) (evalTo_var (n := "eb_s") rfl))
        (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
        (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
      subst mR'; simp only [instanceName_plain_some, ← Nat.cast_mul, ← Nat.cast_add] at hFR
      have hmaPos : 0 < fp32Sig a := Nat.pos_of_ne_zero (fun h => hza ((fp32Sig_eq_zero_iff a).mp h))
      have hmbPos : 0 < fp32Sig b := Nat.pos_of_ne_zero (fun h => hzb ((fp32Sig_eq_zero_iff b).mp h))
      have hmaLt := fp32Sig_lt a; have hmbLt := fp32Sig_lt b
      have heaB := expShifted_bounds haFin; have hebB := expShifted_bounds hbFin
      have hsumE : fp32ExpField a + (if fp32ExpField a = 0 then 1 else 0) +
          (fp32ExpField b + (if fp32ExpField b = 0 then 1 else 0)) ≤ 508 := by omega
      have hsumE2 : 2 ≤ fp32ExpField a + (if fp32ExpField a = 0 then 1 else 0) +
          (fp32ExpField b + (if fp32ExpField b = 0 then 1 else 0)) := by omega
      have hsrLt : srN < 2 := by unfold srN; split <;> omega
      obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hsrLt (Nat.mul_pos hmaPos hmbPos) (by nlinarith)
        hsumE2 hsumE (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out)
        (fp32Sign a != fp32Sign b) hFR
      subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBr
      have hratEq : (if srN = 1 then (-1 : ℚ) else 1) * ((fp32Sig a * fp32Sig b : Nat) : ℚ) *
          (2 : ℚ) ^ (((fp32ExpField a + (if fp32ExpField a = 0 then 1 else 0) +
            (fp32ExpField b + (if fp32ExpField b = 0 then 1 else 0)) : Nat) : Int) - 300) =
          fp32ToRat a * fp32ToRat b := by
        unfold fp32ToRat
        have hexp : (((fp32ExpField a + (if fp32ExpField a = 0 then 1 else 0) +
            (fp32ExpField b + (if fp32ExpField b = 0 then 1 else 0)) : Nat) : Int) - 300) =
            fp32Exp a + fp32Exp b := by
          have haE := exp_of_shifted haFin; have hbE := exp_of_shifted hbFin
          push_cast at haE hbE ⊢; omega
        rw [hexp, zpow_add₀ (by norm_num), Nat.cast_mul]
        have haS := fp32Sign_lt a; have hbS := fp32Sign_lt b
        rcases (by omega : fp32Sign a = 0 ∨ fp32Sign a = 1) with ha | ha <;>
          rcases (by omega : fp32Sign b = 0 ∨ fp32Sign b = 1) with hb | hb <;>
          simp [srN, ha, hb] <;> ring
      rw [hratEq] at hRnd
      exact ⟨(fp32_eq_pack rfl rfl rfl).trans hRnd.symm, hm1⟩
  obtain ⟨houtEq, rfl⟩ := houtEq
  rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  exact ⟨a, b, out, haFin, hbFin, hoNonNaN, rfl, rfl, rfl, houtEq, rfl, rfl⟩

/-- **Exact `EvalFn` soundness of `Fp32Hinted::verify_fp32_add`**:
enforces `a, b` are finite non-NaN binary32 words and `out = fp32AddRneSpec a b` bit-for-bit! -/
theorem verify_fp32_add_eval_sound {xa xb xout : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::verify_fp32_add" [.field xa, .field xb, .field xout] h r h') :
    ∃ a b out : UInt32,
      isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xout = (out.toNat : F) ∧
      out = fp32AddRneSpec a b ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_fp32_add (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.verify_fp32_add] at body
  obtain ⟨a, rfl, body⟩ := step_unpack_array7 (varName := "a") rfl body
  obtain ⟨b, rfl, body⟩ := step_unpack_array7 (varName := "b") rfl body
  obtain ⟨out, bsO, rfl, hMO, body⟩ := step_unpack_wild (varName := "out") rfl body
  rw [matchPattern_array7_out] at hMO; cases hMO
  obtain ⟨ha255, body⟩ := step_assertEq (evalTo_var (n := "a255") rfl) (evalTo_lit 0) body
  obtain ⟨hb255, body⟩ := step_assertEq (evalTo_var (n := "b255") rfl) (evalTo_lit 0) body
  obtain ⟨hoNaN, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "o255") rfl) (evalTo_var (n := "fo") rfl)) (evalTo_lit 0) body
  have haFin : isFinite32 a := by
    unfold isFinite32; have := fp32ExpField_lt a
    by_contra hge
    have heq : fp32ExpField a = 255 := by omega
    simp [heq] at ha255
  have hbFin : isFinite32 b := by
    unfold isFinite32; have := fp32ExpField_lt b
    by_contra hge
    have heq : fp32ExpField b = 255 := by omega
    simp [heq] at hb255
  have hoNonNaN : isNonNaN32 out := by
    intro h255; simp [h255] at hoNaN
    exact natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hoNaN
  obtain ⟨_, m1, bs1, hMatchA, hM1, body⟩ := body.letValue_inv
  obtain ⟨inpA, mScA, bsScA, brScA, hScA, hSelA, hBrA⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchA
  obtain ⟨rfl, hmScA⟩ := evalTo_var (n := "za") rfl inpA mScA hScA; subst mScA
  have houtEq : out = fp32AddRneSpec a b ∧ m1 = h := by
    by_cases hza : isZero32 a
    · have hne0 : ¬ ((0 : F) = if isZero32 a then 1 else 0) := by simp [hza]
      simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelA
      rcases hSelA with ⟨rfl, rfl⟩
      obtain ⟨_, m2, bs2, hMatchB, hM2, hBrA⟩ := hBrA.letValue_inv
      obtain ⟨inpB, mScB, bsScB, brScB, hScB, hSelB, hBrB⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchB
      obtain ⟨rfl, hmScB⟩ := evalTo_var (n := "zb") rfl inpB mScB hScB; subst mScB
      have hres2 : out = fp32AddRneSpec a b ∧ m2 = h := by
        by_cases hzb : isZero32 b
        · have hne0b : ¬ ((0 : F) = if isZero32 b then 1 else 0) := by simp [hzb]
          simp only [hne0b, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelB
          rcases hSelB with ⟨rfl, rfl⟩
          obtain ⟨hso, hBrB⟩ := step_assertEq (evalTo_var (n := "so") rfl)
            (evalTo_mul (evalTo_var (n := "sa") rfl) (evalTo_var (n := "sb") rfl)) hBrB
          obtain ⟨heo, hBrB⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 0) hBrB
          obtain ⟨hfo, hBrB⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBrB
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrB
          have hsoE : fp32Sign out = fp32Sign a * fp32Sign b :=
            natCast_inj (lt_trans (fp32Sign_lt out) (by decide))
              (by have := fp32Sign_lt a; have := fp32Sign_lt b; nlinarith) (by push_cast; exact hso)
          have heoE : fp32ExpField out = 0 := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (by decide) heo
          have hfoE : fp32Frac out = 0 := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hfo
          refine ⟨?_, hm2⟩
          unfold fp32AddRneSpec fp32RoundRneRat
          rw [(fp32ToRat_eq_zero_iff a).mpr hza, (fp32ToRat_eq_zero_iff b).mpr hzb, add_zero, ite_true_of rfl]
          have hsEq : (if decide (isZero32 a ∧ isZero32 b ∧ fp32Sign a = 1 ∧ fp32Sign b = 1) then 1 else 0) =
              fp32Sign a * fp32Sign b := by
            have := fp32Sign_lt a; have := fp32Sign_lt b
            rcases (by omega : fp32Sign a = 0 ∨ fp32Sign a = 1) with ha | ha <;>
              rcases (by omega : fp32Sign b = 0 ∨ fp32Sign b = 1) with hb | hb <;>
              simp [hza, hzb, ha, hb]
          rw [hsEq]; exact fp32_eq_pack hsoE heoE hfoE
        · simp only [hzb, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSelB
          rcases hSelB with ⟨rfl, rfl⟩
          obtain ⟨hso, hBrB⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sb") rfl) hBrB
          obtain ⟨heo, hBrB⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "eb") rfl) hBrB
          obtain ⟨hfo, hBrB⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "fb") rfl) hBrB
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrB
          have hsoE : fp32Sign out = fp32Sign b := natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (lt_trans (fp32Sign_lt b) (by decide)) hso
          have heoE : fp32ExpField out = fp32ExpField b := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (lt_trans (fp32ExpField_lt b) (by decide)) heo
          have hfoE : fp32Frac out = fp32Frac b := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (lt_trans (fp32Frac_lt b) (by decide)) hfo
          have houtB : out = b := fp32_ext hsoE heoE hfoE
          have haddB : fp32AddRneSpec a b = b := by
            unfold fp32AddRneSpec
            rw [(fp32ToRat_eq_zero_iff a).mpr hza, zero_add]
            simpa using fp32RoundRneRat_absorb hbFin hzb (δ := 0) (by simp; exact zpow_pos (by norm_num) _)
          exact ⟨houtB.trans haddB.symm, hm2⟩
      obtain ⟨hEq, rfl⟩ := hres2
      rw [matchPattern_wildcard] at hM2; cases hM2
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBrA
      exact ⟨hEq, hm1⟩
    · simp only [hza, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSelA
      rcases hSelA with ⟨rfl, rfl⟩
      obtain ⟨_, m2, bs2, hMatchB, hM2, hBrA⟩ := hBrA.letValue_inv
      obtain ⟨inpB, mScB, bsScB, brScB, hScB, hSelB, hBrB⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchB
      obtain ⟨rfl, hmScB⟩ := evalTo_var (n := "zb") rfl inpB mScB hScB; subst mScB
      have hres2 : out = fp32AddRneSpec a b ∧ m2 = h := by
        by_cases hzb : isZero32 b
        · have hne0b : ¬ ((0 : F) = if isZero32 b then 1 else 0) := by simp [hzb]
          simp only [hne0b, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelB
          rcases hSelB with ⟨rfl, rfl⟩
          obtain ⟨hso, hBrB⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sa") rfl) hBrB
          obtain ⟨heo, hBrB⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "ea") rfl) hBrB
          obtain ⟨hfo, hBrB⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "fa") rfl) hBrB
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrB
          have hsoE : fp32Sign out = fp32Sign a := natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (lt_trans (fp32Sign_lt a) (by decide)) hso
          have heoE : fp32ExpField out = fp32ExpField a := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (lt_trans (fp32ExpField_lt a) (by decide)) heo
          have hfoE : fp32Frac out = fp32Frac a := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (lt_trans (fp32Frac_lt a) (by decide)) hfo
          have houtA : out = a := fp32_ext hsoE heoE hfoE
          have haddA : fp32AddRneSpec a b = a := by
            unfold fp32AddRneSpec
            rw [(fp32ToRat_eq_zero_iff b).mpr hzb, add_zero]
            simpa using fp32RoundRneRat_absorb haFin hza (δ := 0) (by simp; exact zpow_pos (by norm_num) _)
          exact ⟨houtA.trans haddA.symm, hm2⟩
        · -- Both `a` and `b` are nonzero!
          simp only [hzb, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSelB
          rcases hSelB with ⟨rfl, rfl⟩
          obtain ⟨hV, mH, _, hHint, hMH, hBrB⟩ := hBrB.letValue_inv
          obtain ⟨keyV, hC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
          obtain ⟨_, hmH⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 4)
            (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl) evalArgsTo_nil)))) keyV mH hKey
          subst mH
          obtain ⟨ws, hlen3, hwVal⟩ := constant_typed_field_tuple (n := 3)
            (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
          rcases ws with _ | ⟨swapF, _ | ⟨farF, _ | ⟨negDF, _ | _⟩⟩⟩
          all_goals simp at hlen3
          simp only [hwVal, List.map_cons, List.map_nil] at hMH
          have hpat3 : W.matchPattern [] h (.array [.bind "swap", .bind "far", .bind "neg_d"])
              (.tuple [.field swapF, .field farF, .field negDF]) =
              .ok (some [("swap", .field swapF), ("far", .field farF), ("neg_d", .field negDF)]) := by
            simp [World.matchPattern, matchPatternWith, matchListWith]
          rw [hpat3] at hMH; cases hMH
          obtain ⟨hswB, hBrB⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "swap") rfl) (evalTo_sub (evalTo_var (n := "swap") rfl) (evalTo_lit 1))) (evalTo_lit 0) hBrB
          obtain ⟨hfarB, hBrB⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "far") rfl) (evalTo_sub (evalTo_var (n := "far") rfl) (evalTo_lit 1))) (evalTo_lit 0) hBrB
          -- Pick `(hi, lo)` according to `swap`
          set hi : UInt32 := if swapF = 0 then a else b
          set lo : UInt32 := if swapF = 0 then b else a
          have hhiFin : isFinite32 hi := by unfold hi; split <;> assumption
          have hloFin : isFinite32 lo := by unfold lo; split <;> assumption
          have hhiNz : ¬ isZero32 hi := by unfold hi; split <;> assumption
          have hloNz : ¬ isZero32 lo := by unfold lo; split <;> assumption
          have hsumSym : fp32ToRat a + fp32ToRat b = fp32ToRat hi + fp32ToRat lo := by
            unfold hi lo; split
            · rfl
            · ring
          have hsw01 := bool_of_mul_sub_one hswB
          obtain ⟨hlV, mSw, bsSw, hMatchSw, hMSw, hBrB⟩ := hBrB.letValue_inv
          obtain ⟨inpSw, mScSw, _, _, hScSw, hSelSw, hBrSw⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchSw
          obtain ⟨rfl, hmScSw⟩ := evalTo_var (n := "swap") rfl inpSw mScSw hScSw; subst mScSw
          have hhlEq : hlV = .tuple [
              .field (fp32Sign hi : F), .field (fp32ExpField hi : F), .field (fp32Frac hi : F),
              .field (fp32Sig hi : F), .field ((fp32ExpField hi + if fp32ExpField hi = 0 then 1 else 0 : Nat) : F),
              .field (fp32Sign lo : F), .field (fp32Sig lo : F),
              .field ((fp32ExpField lo + if fp32ExpField lo = 0 then 1 else 0 : Nat) : F)] ∧ mSw = h := by
            rcases hsw01 with rfl | rfl
            · simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                Option.some.injEq, Prod.mk.injEq] at hSelSw
              rcases hSelSw with ⟨rfl, rfl⟩
              simpa [hi, lo] using (evalTo_array
                (evalArgsTo_cons (evalTo_var (n := "sa") rfl) (evalArgsTo_cons (evalTo_var (n := "ea") rfl)
                (evalArgsTo_cons (evalTo_var (n := "fa") rfl) (evalArgsTo_cons (evalTo_var (n := "ma") rfl)
                (evalArgsTo_cons (evalTo_var (n := "ea_s") rfl) (evalArgsTo_cons (evalTo_var (n := "sb") rfl)
                (evalArgsTo_cons (evalTo_var (n := "mb") rfl) (evalArgsTo_cons (evalTo_var (n := "eb_s") rfl)
                  evalArgsTo_nil))))))))) hlV mSw hBrSw
            · have hne0 : ¬ ((0 : F) = 1) := by decide
              simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelSw
              rcases hSelSw with ⟨rfl, rfl⟩
              have h10 : ¬ ((1 : F) = 0) := by decide
              simpa [hi, lo, h10] using (evalTo_array
                (evalArgsTo_cons (evalTo_var (n := "sb") rfl) (evalArgsTo_cons (evalTo_var (n := "eb") rfl)
                (evalArgsTo_cons (evalTo_var (n := "fb") rfl) (evalArgsTo_cons (evalTo_var (n := "mb") rfl)
                (evalArgsTo_cons (evalTo_var (n := "eb_s") rfl) (evalArgsTo_cons (evalTo_var (n := "sa") rfl)
                (evalArgsTo_cons (evalTo_var (n := "ma") rfl) (evalArgsTo_cons (evalTo_var (n := "ea_s") rfl)
                  evalArgsTo_nil))))))))) hlV mSw hBrSw
          obtain ⟨rfl, hmSw⟩ := hhlEq; subst mSw
          rw [matchPattern_array8_bind] at hMSw; cases hMSw
          have hmod := modulus_eq
          set esHi := fp32ExpField hi + if fp32ExpField hi = 0 then 1 else 0
          set esLo := fp32ExpField lo + if fp32ExpField lo = 0 then 1 else 0
          have hesHiB := expShifted_bounds hhiFin; have hesLoB := expShifted_bounds hloFin
          have hBrB := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "es_hi") rfl) (evalTo_var (n := "es_lo") rfl)) hBrB
          obtain ⟨_, mD1, _, hCD1, hMD1, hBrB⟩ := hBrB.letValue_inv
          obtain ⟨vsD1, mD1', hAD1, hFD1⟩ := hCD1.call_inv
          obtain ⟨rfl, hmD1'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) vsD1 mD1' hAD1
          subst mD1'; simp only [instanceName_plain_some] at hFD1
          obtain ⟨dN, hd56, hdEqF, rfl, hmD1⟩ := check_u56_eval_sound hFD1
          subst mD1; rw [matchPattern_wildcard] at hMD1; cases hMD1
          obtain ⟨_, mD2, _, hCD2, hMD2, hBrB⟩ := hBrB.letValue_inv
          obtain ⟨vsD2, mD2', hAD2, hFD2⟩ := hCD2.call_inv
          obtain ⟨rfl, hmD2'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 254) evalArgsTo_nil)) vsD2 mD2' hAD2
          subst mD2'; simp only [instanceName_plain_some, hdEqF] at hFD2
          obtain ⟨hd254, rfl, hmD2⟩ := check_le_u56_eval_sound (yn := 254) (by omega) (by omega) hFD2
          subst mD2; rw [matchPattern_wildcard] at hMD2; cases hMD2
          have hdNat : esHi = esLo + dN := by
            have hf : ((esLo + dN : Nat) : F) = (esHi : F) := by push_cast; linear_combination -hdEqF
            exact (natCast_inj (by omega) (by omega) hf).symm
          have hExpDiff : fp32Exp hi = fp32Exp lo + (dN : Int) := by
            have h1 := exp_of_shifted hhiFin; have h2 := exp_of_shifted hloFin; omega
          -- Match on `far`
          obtain ⟨_, mFar, _, hMFar, hPFar, hBrB⟩ := hBrB.letValue_inv
          obtain ⟨inpF, mScF, _, _, hScF, hSelF, hBrF⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMFar
          obtain ⟨rfl, hmScF⟩ := evalTo_var (n := "far") rfl inpF mScF hScF; subst mScF
          have hresFar : out = fp32AddRneSpec a b ∧ mFar = h := by
            rcases bool_of_mul_sub_one hfarB with rfl | rfl
            · -- `far = 0`: `d ≤ 26`, exact 1-limb addition!
              simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                Option.some.injEq, Prod.mk.injEq] at hSelF
              rcases hSelF with ⟨rfl, rfl⟩
              obtain ⟨_, mF1, _, hCF1, hMF1, hBrF⟩ := hBrF.letValue_inv
              obtain ⟨vsF1, mF1', hAF1, hFF1⟩ := hCF1.call_inv
              obtain ⟨rfl, hmF1'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 26) evalArgsTo_nil)) vsF1 mF1' hAF1
              subst mF1'; simp only [instanceName_plain_some, hdEqF] at hFF1
              obtain ⟨hd26, rfl, hmF1⟩ := check_le_u56_eval_sound (yn := 26) (by omega) (by omega) hFF1
              subst mF1; rw [matchPattern_wildcard] at hMF1; cases hMF1
              obtain ⟨aHiV, mF2, _, hCF2, hMF2, hBrF⟩ := hBrF.letValue_inv
              obtain ⟨lx, ry, my, hL, hR, hop⟩ := hCF2.binary_inv
              obtain ⟨rfl, hmL⟩ := evalTo_var (n := "m_hi") rfl lx my hL; subst my
              obtain ⟨vsP, mP', hAP, hFP⟩ := hR.call_inv
              obtain ⟨rfl, hmP'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) vsP mP' hAP
              subst mP'; simp only [instanceName_plain_some, hdEqF] at hFP
              obtain ⟨kP, hkP64, hkPEq, rfl, hmF2⟩ := pow2_u6_eval_sound hFP
              have hkP : kP = dN := (natCast_inj (by omega) (by omega) hkPEq).symm
              subst kP; subst mF2
              simp only [evalBinOp, Except.ok.injEq] at hop; subst aHiV
              rw [matchPattern_bind] at hMF2; cases hMF2
              set aHiN : Nat := fp32Sig hi * 2 ^ dN
              have haHiF : (fp32Sig hi : F) * ((2 ^ dN : Nat) : F) = (aHiN : F) := by push_cast [aHiN]; ring
              set sameSN : Nat := if fp32Sign hi = fp32Sign lo then 1 else 0
              have hsameSF : 1 - ((fp32Sign hi : F) + (fp32Sign lo : F) - 2 * (fp32Sign hi : F) * (fp32Sign lo : F)) = (sameSN : F) :=
                eq_bit_field (fp32Sign_lt hi) (fp32Sign_lt lo)
              have hBrF := step_let_bind (nm := "same_s") (v := .field (sameSN : F))
                (by
                  rw [← hsameSF]
                  exact evalTo_sub (evalTo_lit 1) (evalTo_sub (evalTo_add (evalTo_var (n := "s_hi") rfl) (evalTo_var (n := "s_lo") rfl))
                    (evalTo_mul (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "s_hi") rfl)) (evalTo_var (n := "s_lo") rfl)))) hBrF
              obtain ⟨_, mS, _, hMS, hPS, hBrF⟩ := hBrF.letValue_inv
              obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
              obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
              have hmHiPos : 0 < fp32Sig hi := Nat.pos_of_ne_zero (fun h => hhiNz ((fp32Sig_eq_zero_iff hi).mp h))
              have hmLoPos : 0 < fp32Sig lo := Nat.pos_of_ne_zero (fun h => hloNz ((fp32Sig_eq_zero_iff lo).mp h))
              have haHiPos : 0 < aHiN := Nat.mul_pos hmHiPos (Nat.two_pow_pos dN)
              have haHiLt : aHiN < 2 ^ 50 := by
                have h1 := fp32Sig_lt hi; have h2 : 2 ^ dN ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd26
                calc fp32Sig hi * 2 ^ dN < 2 ^ 24 * 2 ^ dN := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos dN)
                  _ ≤ 2 ^ 24 * 2 ^ 26 := Nat.mul_le_mul_left _ h2
                  _ = 2 ^ 50 := by norm_num
              have hmLoLt := fp32Sig_lt lo
              have hratSplit : fp32ToRat hi + fp32ToRat lo =
                  ((if fp32Sign hi = 1 then (-1 : ℚ) else 1) * (aHiN : ℚ) +
                   (if fp32Sign lo = 1 then (-1 : ℚ) else 1) * (fp32Sig lo : ℚ)) *
                  (2 : ℚ) ^ (((esLo + 150 : Nat) : Int) - 300) := by
                have hexpLo : (((esLo + 150 : Nat) : Int) - 300) = fp32Exp lo := by
                  have h := exp_of_shifted hloFin
                  change (esLo : Int) - 150 = fp32Exp lo at h
                  push_cast; omega
                rw [hexpLo]; unfold fp32ToRat
                rw [hExpDiff, zpow_add₀ (by norm_num), zpow_natCast]
                push_cast [aHiN]; ring
              have hzsFalse : decide (isZero32 a ∧ isZero32 b ∧ fp32Sign a = 1 ∧ fp32Sign b = 1) = false := by
                simp [hza]
              have hesLo150 : (esLo : F) + 150 = ((esLo + 150 : Nat) : F) := by push_cast; ring
              have hresS : out = fp32AddRneSpec a b ∧ mS = h := by
                by_cases hsame : fp32Sign hi = fp32Sign lo
                · have hne0 : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                  simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                    pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                  rcases hSelS with ⟨rfl, rfl⟩
                  obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                  obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                  obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "s_hi") rfl)
                    (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_hi") rfl) (evalTo_var (n := "m_lo") rfl))
                    (evalArgsTo_cons (evalTo_add (evalTo_var (n := "es_lo") rfl) (evalTo_lit 150))
                    (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                    (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                  subst mR'; simp only [instanceName_plain_some, haHiF, hesLo150, ← Nat.cast_add] at hFR
                  obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound (fp32Sign_lt hi) (by omega) (by omega)
                    (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                  subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                  obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                  refine ⟨?_, hmS⟩
                  unfold fp32AddRneSpec; rw [hzsFalse, hsumSym, hratSplit, hsame]
                  have hcomb : ((if fp32Sign lo = 1 then (-1 : ℚ) else 1) * (aHiN : ℚ) +
                      (if fp32Sign lo = 1 then (-1 : ℚ) else 1) * (fp32Sig lo : ℚ)) *
                      (2 : ℚ) ^ (((esLo + 150 : Nat) : Int) - 300) =
                      (if fp32Sign lo = 1 then (-1 : ℚ) else 1) * ((aHiN + fp32Sig lo : Nat) : ℚ) *
                      (2 : ℚ) ^ (((esLo + 150 : Nat) : Int) - 300) := by push_cast; ring
                  rw [hcomb]; rw [hsame] at hRnd
                  exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                    matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                    bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                  rcases hSelS with ⟨rfl, rfl⟩
                  obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                  obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                  obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "s_hi") rfl)
                    (evalArgsTo_cons (evalTo_var (n := "a_hi") rfl) (evalArgsTo_cons (evalTo_var (n := "s_lo") rfl)
                    (evalArgsTo_cons (evalTo_var (n := "m_lo") rfl) (evalArgsTo_cons (evalTo_add (evalTo_var (n := "es_lo") rfl) (evalTo_lit 150))
                    (evalArgsTo_cons (evalTo_var (n := "neg_d") rfl) (evalArgsTo_cons (evalTo_var (n := "so") rfl)
                    (evalArgsTo_cons (evalTo_var (n := "eo") rfl) (evalArgsTo_cons (evalTo_var (n := "fo") rfl)
                      evalArgsTo_nil))))))))) vsR mR' hAR
                  subst mR'; simp only [instanceName_plain_some, haHiF, hesLo150] at hFR
                  obtain ⟨hRnd, rfl, hmR⟩ := check_opp_sign_1limb_eval_sound (fp32Sign_lt hi) (fp32Sign_lt lo) hsame
                    haHiPos (by omega) hmLoPos (by omega) (by omega) (by omega)
                    (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false (fun _ => rfl) hFR
                  subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                  obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                  refine ⟨?_, hmS⟩
                  unfold fp32AddRneSpec; rw [hzsFalse, hsumSym, hratSplit]
                  exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
              obtain ⟨hEq, rfl⟩ := hresS
              rw [matchPattern_wildcard] at hPS; cases hPS
              obtain ⟨_, hmFar⟩ := evalTo_lit 0 _ mFar hBrF
              exact ⟨hEq, hmFar⟩
            · -- `far = 1`: `d ≥ 27`, `|lo| < (1/8)*2^E_hi < (1/4)*2^E_hi => out == hi`!
              have hne0 : ¬ ((0 : F) = 1) := by decide
              simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelF
              rcases hSelF with ⟨rfl, rfl⟩
              obtain ⟨_, mF1, _, hCF1, hMF1, hBrF⟩ := hBrF.letValue_inv
              obtain ⟨vsF1, mF1', hAF1, hFF1⟩ := hCF1.call_inv
              obtain ⟨rfl, hmF1'⟩ := (evalArgsTo_cons (evalTo_lit 27) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vsF1 mF1' hAF1
              subst mF1'; simp only [instanceName_plain_some, hdEqF] at hFF1
              obtain ⟨hd27, rfl, hmF1⟩ := check_le_u56_eval_sound (xn := 27) (by omega) (by omega) hFF1
              subst mF1; rw [matchPattern_wildcard] at hMF1; cases hMF1
              obtain ⟨hso, hBrF⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "s_hi") rfl) hBrF
              obtain ⟨heo, hBrF⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "e_hi") rfl) hBrF
              obtain ⟨hfo, hBrF⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "f_hi") rfl) hBrF
              obtain ⟨_, hmFar⟩ := evalTo_lit 0 _ mFar hBrF
              have hsoE : fp32Sign out = fp32Sign hi := natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (lt_trans (fp32Sign_lt hi) (by decide)) hso
              have heoE : fp32ExpField out = fp32ExpField hi := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (lt_trans (fp32ExpField_lt hi) (by decide)) heo
              have hfoE : fp32Frac out = fp32Frac hi := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (lt_trans (fp32Frac_lt hi) (by decide)) hfo
              have houtHi : out = hi := fp32_ext hsoE heoE hfoE
              have hloSmall : |fp32ToRat lo| < (2 : ℚ) ^ (fp32Exp hi - 2) := by
                rw [fp32ToRat_abs]
                have hSigLt : (fp32Sig lo : ℚ) < (2 : ℚ) ^ (24 : Int) := by
                  have := fp32Sig_lt lo; exact_mod_cast this
                have hpos : (0 : ℚ) < (2 : ℚ) ^ (fp32Exp lo) := zpow_pos (by norm_num) _
                have h1 : (fp32Sig lo : ℚ) * (2 : ℚ) ^ (fp32Exp lo) < (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ (fp32Exp lo) :=
                  mul_lt_mul_of_pos_right hSigLt hpos
                rw [← zpow_add₀ (by norm_num)] at h1
                have h2 : (2 : ℚ) ^ ((24 : Int) + fp32Exp lo) ≤ (2 : ℚ) ^ (fp32Exp hi - 2) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
                linarith
              have haddHi : fp32AddRneSpec a b = hi := by
                unfold fp32AddRneSpec; rw [hsumSym]
                exact fp32RoundRneRat_absorb hhiFin hhiNz hloSmall
              exact ⟨houtHi.trans haddHi.symm, hmFar⟩
          obtain ⟨hEq, rfl⟩ := hresFar
          rw [matchPattern_wildcard] at hPFar; cases hPFar
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrB
          exact ⟨hEq, hm2⟩
      obtain ⟨hEq, rfl⟩ := hres2
      rw [matchPattern_wildcard] at hM2; cases hM2
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBrA
      exact ⟨hEq, hm1⟩
  obtain ⟨houtEq, rfl⟩ := houtEq
  rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  exact ⟨a, b, out, haFin, hbFin, hoNonNaN, rfl, rfl, rfl, houtEq, rfl, rfl⟩

/-- Helper: when `Mp = fp32Sig a * fp32Sig b` with `Ep = fp32Exp a + fp32Exp b ≥ -143`,
at least one of `a, b` is normal, so `2^23 ≤ Mp`! -/
private theorem fma_mp_ge_2pow23 {a b : UInt32} (haNz : ¬ isZero32 a) (hbNz : ¬ isZero32 b)
    (hEp : -143 ≤ fp32Exp a + fp32Exp b) : 2 ^ 23 ≤ fp32Sig a * fp32Sig b := by
  have haPos : 1 ≤ fp32Sig a := Nat.pos_of_ne_zero (fun h => haNz ((fp32Sig_eq_zero_iff a).mp h))
  have hbPos : 1 ≤ fp32Sig b := Nat.pos_of_ne_zero (fun h => hbNz ((fp32Sig_eq_zero_iff b).mp h))
  by_cases hea : fp32ExpField a = 0
  · have hEa : fp32Exp a = -149 := by unfold fp32Exp; simp [hea]
    have heb : fp32ExpField b ≠ 0 := by
      intro hb0
      have hEb : fp32Exp b = -149 := by unfold fp32Exp; simp [hb0]
      omega
    have hMb : 2 ^ 23 ≤ fp32Sig b := by unfold fp32Sig; simp [heb]
    calc 2 ^ 23 = 1 * 2 ^ 23 := by omega
      _ ≤ fp32Sig a * fp32Sig b := Nat.mul_le_mul haPos hMb
  · have hMa : 2 ^ 23 ≤ fp32Sig a := by unfold fp32Sig; simp [hea]
    calc 2 ^ 23 = 2 ^ 23 * 1 := by omega
      _ ≤ fp32Sig a * fp32Sig b := Nat.mul_le_mul hMa hbPos

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- **Exact `EvalFn` soundness of `Fp32Hinted::verify_fp32_fma`**:
enforces `a, b, c` are finite non-NaN binary32 words and `out = fp32FmaRneSpec a b c` bit-for-bit! -/
theorem verify_fp32_fma_eval_sound {xa xb xc xout : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::verify_fp32_fma" [.field xa, .field xb, .field xc, .field xout] h r h') :
    ∃ a b c out : UInt32,
      isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧ xout = (out.toNat : F) ∧
      out = fp32FmaRneSpec a b c ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_fp32_fma (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.verify_fp32_fma] at body
  obtain ⟨a, bsA, rfl, hMA, body⟩ := step_unpack_wild (varName := "a") rfl body
  rw [matchPattern_array7_ab] at hMA; cases hMA
  obtain ⟨b, bsB, rfl, hMB, body⟩ := step_unpack_wild (varName := "b") rfl body
  rw [matchPattern_array7_ab] at hMB; cases hMB
  obtain ⟨c, rfl, body⟩ := step_unpack_array7 (varName := "c") rfl body
  obtain ⟨out, bsO, rfl, hMO, body⟩ := step_unpack_wild (varName := "out") rfl body
  rw [matchPattern_array7_out] at hMO; cases hMO
  obtain ⟨ha255, body⟩ := step_assertEq (evalTo_var (n := "a255") rfl) (evalTo_lit 0) body
  obtain ⟨hb255, body⟩ := step_assertEq (evalTo_var (n := "b255") rfl) (evalTo_lit 0) body
  obtain ⟨hc255, body⟩ := step_assertEq (evalTo_var (n := "c255") rfl) (evalTo_lit 0) body
  obtain ⟨hoNaN, body⟩ := step_assertEq (evalTo_mul (evalTo_var (n := "o255") rfl) (evalTo_var (n := "fo") rfl)) (evalTo_lit 0) body
  have haFin : isFinite32 a := by
    unfold isFinite32; have := fp32ExpField_lt a
    by_contra hge
    have heq : fp32ExpField a = 255 := by omega
    simp [heq] at ha255
  have hbFin : isFinite32 b := by
    unfold isFinite32; have := fp32ExpField_lt b
    by_contra hge
    have heq : fp32ExpField b = 255 := by omega
    simp [heq] at hb255
  have hcFin : isFinite32 c := by
    unfold isFinite32; have := fp32ExpField_lt c
    by_contra hge
    have heq : fp32ExpField c = 255 := by omega
    simp [heq] at hc255
  have hoNonNaN : isNonNaN32 out := by
    intro h255; simp [h255] at hoNaN
    exact natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hoNaN
  set spN : Nat := if fp32Sign a != fp32Sign b then 1 else 0
  have hspF : (fp32Sign a : F) + (fp32Sign b : F) - 2 * (fp32Sign a : F) * (fp32Sign b : F) = (spN : F) :=
    xor_bit_field (fp32Sign_lt a) (fp32Sign_lt b)
  have hspLt : spN < 2 := by unfold spN; split <;> omega
  have body := step_let_bind (nm := "sp") (v := .field (spN : F))
    (by
      rw [← hspF]
      exact evalTo_sub (evalTo_add (evalTo_var (n := "sa") rfl) (evalTo_var (n := "sb") rfl))
        (evalTo_mul (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "sa") rfl)) (evalTo_var (n := "sb") rfl))) body
  set zpF : F := (if isZero32 a then 1 else 0) + (if isZero32 b then 1 else 0) -
      (if isZero32 a then 1 else 0) * (if isZero32 b then 1 else 0)
  have body := step_let_bind (nm := "zp") (v := .field zpF)
    (evalTo_sub (evalTo_add (evalTo_var (n := "za") rfl) (evalTo_var (n := "zb") rfl))
      (evalTo_mul (evalTo_var (n := "za") rfl) (evalTo_var (n := "zb") rfl))) body
  obtain ⟨_, m1, _, hMatchP, hM1, body⟩ := body.letValue_inv
  obtain ⟨inpP, mScP, _, _, hScP, hSelP, hBrP⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchP
  obtain ⟨rfl, hmScP⟩ := evalTo_var (n := "zp") rfl inpP mScP hScP; subst mScP
  have houtEq : out = fp32FmaRneSpec a b c ∧ m1 = h := by
    by_cases hzp : isZero32 a ∨ isZero32 b
    · have hzp1 : zpF = 1 := by
        rcases hzp with h0 | h0 <;> by_cases h1 : isZero32 b <;> by_cases h2 : isZero32 a <;>
          simp [zpF, h0, h1, h2]
      have hne0 : ¬ ((0 : F) = zpF) := by rw [hzp1]; decide
      simp only [hne0, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelP
      rcases hSelP with ⟨rfl, rfl⟩
      have hp0 : fp32ToRat a * fp32ToRat b = 0 := by
        rcases hzp with ha0 | hb0
        · rw [(fp32ToRat_eq_zero_iff a).mpr ha0, zero_mul]
        · rw [(fp32ToRat_eq_zero_iff b).mpr hb0, mul_zero]
      obtain ⟨_, m2, _, hMatchC, hM2, hBrP⟩ := hBrP.letValue_inv
      obtain ⟨inpC, mScC, _, _, hScC, hSelC, hBrC⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchC
      obtain ⟨rfl, hmScC⟩ := evalTo_var (n := "zc") rfl inpC mScC hScC; subst mScC
      have hres2 : out = fp32FmaRneSpec a b c ∧ m2 = h := by
        by_cases hzc : isZero32 c
        · have hne0c : ¬ ((0 : F) = if isZero32 c then 1 else 0) := by simp [hzc]
          simp only [hne0c, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelC
          rcases hSelC with ⟨rfl, rfl⟩
          obtain ⟨hso, hBrC⟩ := step_assertEq (evalTo_var (n := "so") rfl)
            (evalTo_mul (evalTo_var (n := "sp") rfl) (evalTo_var (n := "sc") rfl)) hBrC
          obtain ⟨heo, hBrC⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_lit 0) hBrC
          obtain ⟨hfo, hBrC⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_lit 0) hBrC
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrC
          have hsoE : fp32Sign out = spN * fp32Sign c :=
            natCast_inj (lt_trans (fp32Sign_lt out) (by decide))
              (by have := fp32Sign_lt c; nlinarith) (by push_cast; exact hso)
          have heoE : fp32ExpField out = 0 := natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (by decide) heo
          have hfoE : fp32Frac out = 0 := natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (by decide) hfo
          refine ⟨?_, hm2⟩
          unfold fp32FmaRneSpec fp32RoundRneRat
          rw [hp0, (fp32ToRat_eq_zero_iff c).mpr hzc, add_zero, ite_true_of rfl]
          have hsEq : (if decide ((isZero32 a ∨ isZero32 b) ∧ isZero32 c ∧
              (fp32Sign a != fp32Sign b) = true ∧ fp32Sign c = 1) then 1 else 0) = spN * fp32Sign c := by
            have := fp32Sign_lt c
            by_cases hne : (fp32Sign a != fp32Sign b) = true <;>
              rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with hc | hc <;>
              simp [spN, hzp, hzc, hne, hc]
          rw [hsEq]; exact fp32_eq_pack hsoE heoE hfoE
        · simp only [hzc, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSelC
          rcases hSelC with ⟨rfl, rfl⟩
          obtain ⟨hso, hBrC⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sc") rfl) hBrC
          obtain ⟨heo, hBrC⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "ec") rfl) hBrC
          obtain ⟨hfo, hBrC⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "fc") rfl) hBrC
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrC
          have houtC : out = c := fp32_ext
            (natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (lt_trans (fp32Sign_lt c) (by decide)) hso)
            (natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (lt_trans (fp32ExpField_lt c) (by decide)) heo)
            (natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (lt_trans (fp32Frac_lt c) (by decide)) hfo)
          have hfmaC : fp32FmaRneSpec a b c = c := by
            unfold fp32FmaRneSpec; rw [hp0, zero_add]
            simpa using fp32RoundRneRat_absorb hcFin hzc (δ := 0) (by simp; exact zpow_pos (by norm_num) _)
          exact ⟨houtC.trans hfmaC.symm, hm2⟩
      obtain ⟨hEq, rfl⟩ := hres2
      rw [matchPattern_wildcard] at hM2; cases hM2
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBrP
      exact ⟨hEq, hm1⟩
    · have hza : ¬ isZero32 a := fun h => hzp (Or.inl h)
      have hzb : ¬ isZero32 b := fun h => hzp (Or.inr h)
      have hzp0 : zpF = 0 := by simp [zpF, hza, hzb]
      simp only [hzp0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hSelP
      rcases hSelP with ⟨rfl, rfl⟩
      obtain ⟨_, m2, _, hMatchC, hM2, hBrP⟩ := hBrP.letValue_inv
      obtain ⟨inpC, mScC, _, _, hScC, hSelC, hBrC⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMatchC
      obtain ⟨rfl, hmScC⟩ := evalTo_var (n := "zc") rfl inpC mScC hScC; subst mScC
      have hmaPos : 0 < fp32Sig a := Nat.pos_of_ne_zero (fun h => hza ((fp32Sig_eq_zero_iff a).mp h))
      have hmbPos : 0 < fp32Sig b := Nat.pos_of_ne_zero (fun h => hzb ((fp32Sig_eq_zero_iff b).mp h))
      have hmaLt := fp32Sig_lt a; have hmbLt := fp32Sig_lt b
      have heaB := expShifted_bounds haFin; have hebB := expShifted_bounds hbFin; have hecB := expShifted_bounds hcFin
      set mpN : Nat := fp32Sig a * fp32Sig b
      set epOff : Nat := (fp32ExpField a + if fp32ExpField a = 0 then 1 else 0) +
                         (fp32ExpField b + if fp32ExpField b = 0 then 1 else 0)
      set ecOff : Nat := (fp32ExpField c + if fp32ExpField c = 0 then 1 else 0) + 150
      have hmpPos : 0 < mpN := Nat.mul_pos hmaPos hmbPos
      have hmpLt : mpN < 2 ^ 48 := by unfold mpN; nlinarith
      have hepOffB : 2 ≤ epOff ∧ epOff ≤ 508 := by unfold epOff; omega
      have hecOffB : 151 ≤ ecOff ∧ ecOff ≤ 404 := by unfold ecOff; omega
      have hEpEq : (epOff : Int) - 300 = fp32Exp a + fp32Exp b := by
        have h1 := exp_of_shifted haFin; have h2 := exp_of_shifted hbFin; push_cast [epOff] at h1 h2 ⊢; omega
      have hEcEq : (ecOff : Int) - 300 = fp32Exp c := by
        have h1 := exp_of_shifted hcFin; push_cast [ecOff] at h1 ⊢; omega
      have hpRat : fp32ToRat a * fp32ToRat b =
          (if spN = 1 then (-1 : ℚ) else 1) * (mpN : ℚ) * (2 : ℚ) ^ ((epOff : Int) - 300) := by
        rw [hEpEq]; unfold fp32ToRat
        rw [zpow_add₀ (by norm_num)]; push_cast [mpN]
        have h1 := fp32Sign_lt a; have h2 := fp32Sign_lt b
        rcases (by omega : fp32Sign a = 0 ∨ fp32Sign a = 1) with s1 | s1 <;>
          rcases (by omega : fp32Sign b = 0 ∨ fp32Sign b = 1) with s2 | s2 <;>
          simp [spN, s1, s2] <;> ring
      have hcRat : fp32ToRat c =
          (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) := by
        rw [hEcEq]; rfl
      have hzsFalse : decide ((isZero32 a ∨ isZero32 b) ∧ isZero32 c ∧
          (fp32Sign a != fp32Sign b) = true ∧ fp32Sign c = 1) = false := by
        simp [hza, hzb]
      have hres2 : out = fp32FmaRneSpec a b c ∧ m2 = h := by
        by_cases hzc : isZero32 c
        · have hne0c : ¬ ((0 : F) = if isZero32 c then 1 else 0) := by simp [hzc]
          simp only [hne0c, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelC
          rcases hSelC with ⟨rfl, rfl⟩
          obtain ⟨_, mR, _, hCR, hMR, hBrC⟩ := hBrC.letValue_inv
          obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
          obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
            (evalArgsTo_cons (evalTo_mul (evalTo_var (n := "ma") rfl) (evalTo_var (n := "mb") rfl))
            (evalArgsTo_cons (evalTo_add (evalTo_var (n := "ea_s") rfl) (evalTo_var (n := "eb_s") rfl))
            (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
            (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
          subst mR'; simp only [instanceName_plain_some, ← Nat.cast_mul, ← Nat.cast_add] at hFR
          obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound (nVal := mpN) (eOff := epOff) hspLt hmpPos (by omega)
            hepOffB.1 hepOffB.2 (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
          subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrC
          refine ⟨?_, hm2⟩
          unfold fp32FmaRneSpec; rw [hzsFalse, (fp32ToRat_eq_zero_iff c).mpr hzc, add_zero, hpRat]
          exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
        · -- Both `p = a * b` AND `c` are nonzero!
          simp only [hzc, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq, Prod.mk.injEq] at hSelC
          rcases hSelC with ⟨rfl, rfl⟩
          have hmcPos : 0 < fp32Sig c := Nat.pos_of_ne_zero (fun h => hzc ((fp32Sig_eq_zero_iff c).mp h))
          have hmcLt := fp32Sig_lt c
          have hBrC := step_let_bind (nm := "mp") (v := .field (mpN : F))
            (by rw [show (mpN : F) = (fp32Sig a : F) * (fp32Sig b : F) by push_cast [mpN]; ring]
                exact evalTo_mul (evalTo_var (n := "ma") rfl) (evalTo_var (n := "mb") rfl)) hBrC
          have hepOffF : (epOff : F) =
              ((fp32ExpField a + if fp32ExpField a = 0 then 1 else 0 : Nat) : F) +
              ((fp32ExpField b + if fp32ExpField b = 0 then 1 else 0 : Nat) : F) := by
            simp only [epOff, Nat.cast_add]
          have hecOffF : (ecOff : F) =
              ((fp32ExpField c + if fp32ExpField c = 0 then 1 else 0 : Nat) : F) + 150 := by
            simp only [ecOff, Nat.cast_add, Nat.cast_ofNat]
          have hBrC := step_let_bind (nm := "ep_off") (v := .field (epOff : F))
            (by rw [hepOffF]; exact evalTo_add (evalTo_var (n := "ea_s") rfl) (evalTo_var (n := "eb_s") rfl)) hBrC
          have hBrC := step_let_bind (nm := "ec_off") (v := .field (ecOff : F))
            (by rw [hecOffF]; exact evalTo_add (evalTo_var (n := "ec_s") rfl) (evalTo_lit 150)) hBrC
          set sameSN : Nat := if spN = fp32Sign c then 1 else 0
          have hsameSF : 1 - ((spN : F) + (fp32Sign c : F) - 2 * (spN : F) * (fp32Sign c : F)) = (sameSN : F) :=
            eq_bit_field hspLt (fp32Sign_lt c)
          have hBrC := step_let_bind (nm := "same_s") (v := .field (sameSN : F))
            (by rw [← hsameSF]; exact evalTo_sub (evalTo_lit 1) (evalTo_sub (evalTo_add (evalTo_var (n := "sp") rfl) (evalTo_var (n := "sc") rfl))
              (evalTo_mul (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "sp") rfl)) (evalTo_var (n := "sc") rfl)))) hBrC
          obtain ⟨hV, mH, _, hHint, hMH, hBrC⟩ := hBrC.letValue_inv
          obtain ⟨keyV, hC, hKey, hTyped, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
          obtain ⟨_, hmH⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 5)
            (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
            (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil))))) keyV mH hKey
          subst mH
          obtain ⟨ws, hlen2, hwVal⟩ := constant_typed_field_tuple (n := 2)
            (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTyped)
          rcases ws with _ | ⟨caseF, _ | ⟨negDF, _ | _⟩⟩
          all_goals simp at hlen2
          simp only [hwVal, List.map_cons, List.map_nil] at hMH
          have hpat2 : W.matchPattern [] h (.array [.bind "fma_case", .bind "neg_d"])
              (.tuple [.field caseF, .field negDF]) =
              .ok (some [("fma_case", .field caseF), ("neg_d", .field negDF)]) := by
            simp [World.matchPattern, matchPatternWith, matchListWith]
          rw [hpat2] at hMH; cases hMH
          obtain ⟨_, mCase, _, hMCase, hPCase, hBrC⟩ := hBrC.letValue_inv
          obtain ⟨inpCase, mScCase, _, _, hScCase, hSelCase, hBrCase⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMCase
          obtain ⟨rfl, hmScCase⟩ := evalTo_var (n := "fma_case") rfl inpCase mScCase hScCase; subst mScCase
          have hresCase : out = fp32FmaRneSpec a b c ∧ mCase = h := by
            by_cases hc0 : caseF = 0
            · -- Case 0: Far-C (`Ec - Ep ≥ 52`) -> `out == c`
              subst hc0
              simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                Option.some.injEq, Prod.mk.injEq] at hSelCase
              rcases hSelCase with ⟨rfl, rfl⟩
              have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ec_off") rfl) (evalTo_var (n := "ep_off") rfl)) hBrCase
              obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
              obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
              obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_lit 52) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vs1 m1'' hA1
              subst m1''; simp only [instanceName_plain_some] at hF1
              have bodyC1 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF1
              dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC1
              obtain ⟨vsU1, mU1, hAU1, hFU1⟩ := bodyC1.call_inv
              obtain ⟨rfl, hmU1⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU1 mU1 hAU1
              subst mU1; simp only [instanceName_plain_some] at hFU1
              obtain ⟨d1, hd1, hd1Eq, rfl, hm1'⟩ := check_u56_eval_sound hFU1
              subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
              obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
              obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
              obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 402) evalArgsTo_nil)) vs2 m2'' hA2
              subst m2''; simp only [instanceName_plain_some] at hF2
              have bodyC2 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF2
              dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC2
              obtain ⟨vsU2, mU2, hAU2, hFU2⟩ := bodyC2.call_inv
              obtain ⟨rfl, hmU2⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU2 mU2 hAU2
              subst mU2; simp only [instanceName_plain_some] at hFU2
              obtain ⟨d2, hd2, hd2Eq, rfl, hm2'⟩ := check_u56_eval_sound hFU2
              subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
              have hmod := modulus_eq
              have hdiff52 : epOff + 52 ≤ ecOff := by
                have hsumF : ((52 + d1 + d2 : Nat) : F) = (402 : F) := by push_cast; linear_combination -(hd1Eq) - hd2Eq
                have hsumN : 52 + d1 + d2 = 402 := natCast_inj (by omega) (by decide) hsumF
                have hdifF : ((epOff + 52 + d1 : Nat) : F) = (ecOff : F) := by push_cast; linear_combination -hd1Eq
                have hdifN : epOff + 52 + d1 = ecOff := natCast_inj (by omega) (by omega) hdifF
                omega
              obtain ⟨hso, hBrCase⟩ := step_assertEq (evalTo_var (n := "so") rfl) (evalTo_var (n := "sc") rfl) hBrCase
              obtain ⟨heo, hBrCase⟩ := step_assertEq (evalTo_var (n := "eo") rfl) (evalTo_var (n := "ec") rfl) hBrCase
              obtain ⟨hfo, hBrCase⟩ := step_assertEq (evalTo_var (n := "fo") rfl) (evalTo_var (n := "fc") rfl) hBrCase
              obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
              have houtC : out = c := fp32_ext
                (natCast_inj (lt_trans (fp32Sign_lt out) (by decide)) (lt_trans (fp32Sign_lt c) (by decide)) hso)
                (natCast_inj (lt_trans (fp32ExpField_lt out) (by decide)) (lt_trans (fp32ExpField_lt c) (by decide)) heo)
                (natCast_inj (lt_trans (fp32Frac_lt out) (by decide)) (lt_trans (fp32Frac_lt c) (by decide)) hfo)
              have hpSmall : |fp32ToRat a * fp32ToRat b| < (2 : ℚ) ^ (fp32Exp c - 2) := by
                have hs1 : |if spN = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
                rw [hpRat, abs_mul, abs_mul, hs1, one_mul, abs_of_pos (Nat.cast_pos.mpr hmpPos), abs_of_pos (zpow_pos (by norm_num) _)]
                have hmpLtQ : (mpN : ℚ) < (2 : ℚ) ^ (48 : Int) := by exact_mod_cast hmpLt
                have h1 : (mpN : ℚ) * (2 : ℚ) ^ ((epOff : Int) - 300) < (2 : ℚ) ^ (48 : Int) * (2 : ℚ) ^ ((epOff : Int) - 300) :=
                  mul_lt_mul_of_pos_right hmpLtQ (zpow_pos (by norm_num) _)
                rw [← zpow_add₀ (by norm_num)] at h1
                have h2 : (2 : ℚ) ^ ((48 : Int) + ((epOff : Int) - 300)) ≤ (2 : ℚ) ^ (fp32Exp c - 2) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
                linarith
              have hfmaC : fp32FmaRneSpec a b c = c := by
                unfold fp32FmaRneSpec; rw [add_comm]
                exact fp32RoundRneRat_absorb hcFin hzc hpSmall
              exact ⟨houtC.trans hfmaC.symm, hmCase⟩
            · have hne0 : ¬ ((0 : F) = caseF) := Ne.symm hc0
              by_cases hc1 : caseF = 1
              · -- Case 1: Mid-C sticky (`30 ≤ Ec - Ep ≤ 51`)
                subst hc1
                simp only [hne0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                  ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                  Option.some.injEq, Prod.mk.injEq] at hSelCase
                rcases hSelCase with ⟨rfl, rfl⟩
                have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ec_off") rfl) (evalTo_var (n := "ep_off") rfl)) hBrCase
                obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
                obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_lit 30) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vs1 m1'' hA1
                subst m1''; simp only [instanceName_plain_some] at hF1
                have bodyC1 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF1
                dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC1
                obtain ⟨vsU1, mU1, hAU1, hFU1⟩ := bodyC1.call_inv
                obtain ⟨rfl, hmU1⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU1 mU1 hAU1
                subst mU1; simp only [instanceName_plain_some] at hFU1
                obtain ⟨d1, hd1, hd1Eq, rfl, hm1'⟩ := check_u56_eval_sound hFU1
                subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
                obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
                obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 51) evalArgsTo_nil)) vs2 m2'' hA2
                subst m2''; simp only [instanceName_plain_some] at hF2
                have bodyC2 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF2
                dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC2
                obtain ⟨vsU2, mU2, hAU2, hFU2⟩ := bodyC2.call_inv
                obtain ⟨rfl, hmU2⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU2 mU2 hAU2
                subst mU2; simp only [instanceName_plain_some] at hFU2
                obtain ⟨d2, hd2, hd2Eq, rfl, hm2'⟩ := check_u56_eval_sound hFU2
                subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
                have hmod := modulus_eq
                have hdBnd : 30 + d1 + d2 = 51 ∧ epOff + (30 + d1) = ecOff := by
                  have hsumF : ((30 + d1 + d2 : Nat) : F) = (51 : F) := by push_cast; linear_combination -hd1Eq - hd2Eq
                  have hsumN : 30 + d1 + d2 = 51 := natCast_inj (by omega) (by decide) hsumF
                  have hdifF : ((epOff + (30 + d1) : Nat) : F) = (ecOff : F) := by push_cast; linear_combination -hd1Eq
                  exact ⟨hsumN, natCast_inj (by omega) (by omega) hdifF⟩
                set dN : Nat := 30 + d1
                set kN : Nat := dN - 24
                have hdF : (ecOff : F) - (epOff : F) = (dN : F) := by rw [← hdBnd.2]; push_cast; ring
                have hkF : (dN : F) - 24 = (kN : F) := by rw [Nat.cast_sub (by omega : 24 ≤ dN)]; norm_num
                have hBrCase := step_let_bind (nm := "k") (v := .field (kN : F))
                  (by rw [← hkF, ← hdF]; exact evalTo_sub (evalTo_var (n := "d") rfl) (evalTo_lit 24)) hBrCase
                obtain ⟨pkV, m3', _, hC3, hM3', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs3, m3'', hA3, hF3⟩ := hC3.call_inv
                obtain ⟨rfl, hm3''⟩ := (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil) vs3 m3'' hA3
                subst m3''; simp only [instanceName_plain_some] at hF3
                obtain ⟨kP, hkP64, hkPEq, rfl, hm3'⟩ := pow2_u6_eval_sound hF3
                have hkPE : kP = kN := (natCast_inj (by omega) (by omega) hkPEq).symm
                subst hkPE; subst m3'; rw [matchPattern_bind] at hM3'; cases hM3'
                -- hint [p_hi, p_rem]
                obtain ⟨pV, m4', _, hHintP, hM4', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨_, pC, hKeyP, hTypP, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHintP
                obtain ⟨_, hm4'⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 6)
                  (evalArgsTo_cons (evalTo_var (n := "mp") rfl) (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil)))) _ m4' hKeyP
                subst m4'
                obtain ⟨ps, hlen2p, hpVal⟩ := constant_typed_field_tuple (n := 2)
                  (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTypP)
                rcases ps with _ | ⟨pHiF, _ | ⟨pRemF, _ | _⟩⟩
                all_goals simp at hlen2p
                simp only [hpVal, List.map_cons, List.map_nil] at hM4'
                have hpatP : W.matchPattern [] h (.array [.bind "p_hi", .bind "p_rem"]) (.tuple [.field pHiF, .field pRemF]) =
                    .ok (some [("p_hi", .field pHiF), ("p_rem", .field pRemF)]) := by
                  simp [World.matchPattern, matchPatternWith, matchListWith]
                rw [hpatP] at hM4'; cases hM4'
                -- check_u56(p_hi), check_lt_u56(p_hi, pow2_u6(48 - k)), check_u56(p_rem), check_lt_u56(p_rem, pk)
                obtain ⟨_, m5', _, hC5, hM5', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs5, m5'', hA5, hF5⟩ := hC5.call_inv
                obtain ⟨rfl, hm5''⟩ := (evalArgsTo_cons (evalTo_var (n := "p_hi") rfl) evalArgsTo_nil) vs5 m5'' hA5
                subst m5''; simp only [instanceName_plain_some] at hF5
                obtain ⟨pHi, hpHi56, rfl, rfl, hm5'⟩ := check_u56_eval_sound hF5
                subst m5'; rw [matchPattern_wildcard] at hM5'; cases hM5'
                obtain ⟨_, m6', _, hC6, hM6', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs6, m6'', hA6, hF6⟩ := hC6.call_inv
                obtain ⟨v60, vs61, m6a, rfl, hE60, hA61⟩ := hA6.cons_inv
                obtain ⟨rfl, hm6a⟩ := evalTo_var (n := "p_hi") rfl v60 m6a hE60; subst m6a
                obtain ⟨v61, vs62, m6b, rfl, hE61, hA62⟩ := hA61.cons_inv
                obtain ⟨vs6p, m6p, hA6p, hF6p⟩ := hE61.call_inv
                obtain ⟨rfl, hm6p⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_lit 48) (evalTo_var (n := "k") rfl)) evalArgsTo_nil) vs6p m6p hA6p
                subst m6p; simp only [instanceName_plain_some] at hF6p
                rw [show (48 : F) - (kN : F) = ((48 - kN : Nat) : F) by rw [Nat.cast_sub (by omega : kN ≤ 48)]; norm_num] at hF6p
                obtain ⟨k48, hk48, hk48Eq, rfl, hm6b⟩ := pow2_u6_eval_sound hF6p
                have hk48E : k48 = 48 - kN := (natCast_inj (by omega) (by omega) hk48Eq).symm
                subst hk48E; subst m6b
                obtain ⟨rfl, hm6''⟩ := hA62.nil_inv; subst m6''
                simp only [instanceName_plain_some] at hF6
                obtain ⟨hpHiLt, rfl, hm6'⟩ := check_lt_u56_eval_sound hpHi56 (Nat.pow_le_pow_right (by omega) (by omega)) hF6
                subst m6'; rw [matchPattern_wildcard] at hM6'; cases hM6'
                obtain ⟨_, m7', _, hC7, hM7', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs7, m7'', hA7, hF7⟩ := hC7.call_inv
                obtain ⟨rfl, hm7''⟩ := (evalArgsTo_cons (evalTo_var (n := "p_rem") rfl) evalArgsTo_nil) vs7 m7'' hA7
                subst m7''; simp only [instanceName_plain_some] at hF7
                obtain ⟨pRem, hpRem56, rfl, rfl, hm7'⟩ := check_u56_eval_sound hF7
                subst m7'; rw [matchPattern_wildcard] at hM7'; cases hM7'
                obtain ⟨_, m8', _, hC8, hM8', hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨vs8, m8'', hA8, hF8⟩ := hC8.call_inv
                obtain ⟨rfl, hm8''⟩ := (evalArgsTo_cons (evalTo_var (n := "p_rem") rfl) (evalArgsTo_cons (evalTo_var (n := "pk") rfl) evalArgsTo_nil)) vs8 m8'' hA8
                subst m8''; simp only [instanceName_plain_some] at hF8
                obtain ⟨hpRemLt, rfl, hm8'⟩ := check_lt_u56_eval_sound hpRem56 (Nat.pow_le_pow_right (by omega) (by omega)) hF8
                subst m8'; rw [matchPattern_wildcard] at hM8'; cases hM8'
                obtain ⟨hSplitF, hBrCase⟩ := step_assertEq (evalTo_var (n := "mp") rfl)
                  (evalTo_add (evalTo_mul (evalTo_var (n := "p_hi") rfl) (evalTo_var (n := "pk") rfl)) (evalTo_var (n := "p_rem") rfl)) hBrCase
                have hSplitNat : mpN = pHi * 2 ^ kN + pRem := by
                  have hlt : pHi * 2 ^ kN + pRem < 2 ^ 48 := by
                    have h1 : pHi + 1 ≤ 2 ^ (48 - kN) := by omega
                    calc pHi * 2 ^ kN + pRem < pHi * 2 ^ kN + 2 ^ kN := Nat.add_lt_add_left hpRemLt _
                      _ = (pHi + 1) * 2 ^ kN := by ring
                      _ ≤ 2 ^ (48 - kN) * 2 ^ kN := Nat.mul_le_mul_right _ h1
                      _ = 2 ^ 48 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
                  exact natCast_inj (by omega) (by omega) (by simp only [Nat.cast_add, Nat.cast_mul]; exact hSplitF)
                set spStN : Nat := if pRem = 0 then 0 else 1
                have hspStF : 1 - (if (pRem : F) = 0 then (1 : F) else 0) = (spStN : F) := by
                  have hiff : (pRem : F) = 0 ↔ pRem = 0 := natCast_eq_zero_iff (by omega)
                  by_cases h0 : pRem = 0 <;> simp [spStN, h0, hiff]
                have hBrCase := step_let_bind (nm := "sp_st") (v := .field (spStN : F))
                  (by rw [← hspStF]; exact evalTo_sub (evalTo_lit 1) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "p_rem") rfl) evalArgsTo_nil)
                    (fun _ _ e => is_zero_eval_sound e))) hBrCase
                set aValN : Nat := 2 * (fp32Sig c * 16777216)
                set bValN : Nat := 2 * pHi + spStN
                have hBrCase := step_let_bind (nm := "a_val") (v := .field (aValN : F))
                  (by rw [show (aValN : F) = 2 * ((fp32Sig c : F) * 16777216) by push_cast [aValN]; ring]
                      exact evalTo_mul (evalTo_lit 2) (evalTo_mul (evalTo_var (n := "mc") rfl) (evalTo_lit 16777216))) hBrCase
                have hBrCase := step_let_bind (nm := "b_val") (v := .field (bValN : F))
                  (by rw [show (bValN : F) = 2 * (pHi : F) + (spStN : F) by push_cast [bValN]; ring]
                      exact evalTo_add (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "p_hi") rfl)) (evalTo_var (n := "sp_st") rfl)) hBrCase
                have haValPos : 0 < aValN := by unfold aValN; omega
                have hbValPos : 0 < bValN := by
                  unfold bValN spStN; by_cases hr0 : pRem = 0
                  · simp only [hr0, ↓reduceIte, Nat.add_zero] at hSplitNat ⊢
                    have hpHiNe : pHi ≠ 0 := by intro hp0; rw [hp0, Nat.zero_mul] at hSplitNat; omega
                    omega
                  · simp [hr0]
                have hpHiLt42 : pHi < 2 ^ 42 := lt_of_lt_of_le hpHiLt (Nat.pow_le_pow_right (by omega) (by omega))
                have haValLt : aValN < 2 ^ 49 := by unfold aValN; omega
                have hbValLt : bValN < 2 ^ 44 := by unfold bValN spStN; split <;> omega
                -- Sticky equivalence: `fp32RoundRneRat (p + c) false = fp32RoundRneRat (sticky_sum) false`!
                have hEcSub25 : (ecOff : F) - 25 = ((ecOff - 25 : Nat) : F) := by rw [Nat.cast_sub (by omega)]; norm_num
                have hStickyEq : fp32RoundRneRat (fp32ToRat a * fp32ToRat b + fp32ToRat c) false =
                    fp32RoundRneRat (((if fp32Sign c = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                      (if spN = 1 then (-1 : ℚ) else 1) * (bValN : ℚ)) * (2 : ℚ) ^ (((ecOff - 25 : Nat) : Int) - 300)) false := by
                  rw [hpRat, hcRat]
                  have hexpP : (epOff : Int) - 300 = (fp32Exp c - 24) - (kN : Int) := by omega
                  have hcsLt := fp32Sign_lt c
                  have hsum_decomp : (if spN = 1 then (-1 : ℚ) else 1) * (mpN : ℚ) * (2 : ℚ) ^ ((epOff : Int) - 300) +
                      (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) =
                      (((if fp32Sign c = 1 then (-1 : Int) else 1) * ((fp32Sig c * 16777216 : Nat) : Int) +
                        (if spN = 1 then (-1 : Int) else 1) * (pHi : Int) : Int) : ℚ) * (2 : ℚ) ^ (fp32Exp c - 24) +
                      ((if spN = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((pRem : ℚ) * (2 : ℚ) ^ ((fp32Exp c - 24) - (kN : Int))) := by
                    rw [hSplitNat, hexpP, hEcEq]
                    have h24 : (2 : ℚ) ^ (fp32Exp c) = (16777216 : ℚ) * (2 : ℚ) ^ (fp32Exp c - 24) := by
                      rw [show fp32Exp c = 24 + (fp32Exp c - 24) by omega, zpow_add₀ (by norm_num)]; norm_num
                    have hkPow : (2 : ℚ) ^ ((fp32Exp c - 24) - (kN : Int)) * (2 : ℚ) ^ kN = (2 : ℚ) ^ (fp32Exp c - 24) := by
                      rw [zpow_sub₀ (by norm_num), zpow_natCast, div_mul_cancel₀ _ (by positivity)]
                    rw [h24]; push_cast
                    rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s1 | s1 <;>
                      rcases (by omega : spN = 0 ∨ spN = 1) with s2 | s2
                    · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination (pHi : ℚ) * hkPow
                    · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination -(pHi : ℚ) * hkPow
                    · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination (pHi : ℚ) * hkPow
                    · simp only [s1, s2, ↓reduceIte]; linear_combination -(pHi : ℚ) * hkPow
                  by_cases hr0 : pRem = 0
                  · rw [hsum_decomp, hr0]; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
                    congr 1
                    have heq25 : ((ecOff - 25 : Nat) : Int) - 300 = fp32Exp c - 25 := by omega
                    rw [heq25, show (2 : ℚ) ^ (fp32Exp c - 24) = 2 * (2 : ℚ) ^ (fp32Exp c - 25) by
                      rw [show fp32Exp c - 24 = 1 + (fp32Exp c - 25) by omega, zpow_add₀ (by norm_num), zpow_one]]
                    simp only [aValN, bValN, spStN, hr0, ↓reduceIte, Nat.add_zero]
                    push_cast; rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s1 | s1 <;>
                      rcases (by omega : spN = 0 ∨ spN = 1) with s2 | s2 <;>
                      (simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                  · rw [hsum_decomp]
                    have hδ0 : 0 < (pRem : ℚ) * (2 : ℚ) ^ ((fp32Exp c - 24) - (kN : Int)) :=
                      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) (zpow_pos (by norm_num) _)
                    have hδ1 : (pRem : ℚ) * (2 : ℚ) ^ ((fp32Exp c - 24) - (kN : Int)) < (2 : ℚ) ^ (fp32Exp c - 24) := by
                      rw [zpow_sub₀ (by norm_num), zpow_natCast, mul_div_assoc', div_lt_iff₀ (by positivity)]
                      have : (pRem : ℚ) < ((2 ^ kN : Nat) : ℚ) := by exact_mod_cast hpRemLt
                      rw [Nat.cast_pow, Nat.cast_ofNat] at this
                      nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (fp32Exp c - 24)]
                    have hres : fp32Exp c - 24 ≤ -150 ∨
                        (2 : ℚ) ^ (fp32Exp c - 24 + 25) ≤ |(((if fp32Sign c = 1 then (-1 : Int) else 1) * ((fp32Sig c * 16777216 : Nat) : Int) +
                          (if spN = 1 then (-1 : Int) else 1) * (pHi : Int) : Int) : ℚ) * (2 : ℚ) ^ (fp32Exp c - 24) +
                        ((if spN = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((pRem : ℚ) * (2 : ℚ) ^ ((fp32Exp c - 24) - (kN : Int)))| := by
                      by_cases hcSub : fp32ExpField c = 0
                      · left; unfold fp32Exp; simp [hcSub]
                      · right
                        rw [← hsum_decomp, ← hpRat, ← hcRat]
                        have hMc23 : 2 ^ 23 ≤ fp32Sig c := by unfold fp32Sig; simp [hcSub]
                        have habsC : (2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ (fp32Exp c) ≤ |fp32ToRat c| := by
                          rw [fp32ToRat_abs]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMc23) (le_of_lt (zpow_pos (by norm_num) _))
                        have habsP : |fp32ToRat a * fp32ToRat b| < (2 : ℚ) ^ (18 : Int) * (2 : ℚ) ^ (fp32Exp c) := by
                          have hs1 : |if spN = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
                          rw [hpRat, abs_mul, abs_mul, hs1, one_mul, abs_of_pos (Nat.cast_pos.mpr hmpPos), abs_of_pos (zpow_pos (by norm_num) _)]
                          have h1 : (mpN : ℚ) * (2 : ℚ) ^ ((epOff : Int) - 300) < (2 : ℚ) ^ (48 : Int) * (2 : ℚ) ^ ((epOff : Int) - 300) :=
                            mul_lt_mul_of_pos_right (by exact_mod_cast hmpLt) (zpow_pos (by norm_num) _)
                          rw [← zpow_add₀ (by norm_num)] at h1
                          have h2 : (2 : ℚ) ^ ((48 : Int) + ((epOff : Int) - 300)) ≤ (2 : ℚ) ^ ((18 : Int) + fp32Exp c) :=
                            zpow_le_zpow_right₀ (by norm_num) (by omega)
                          rw [← zpow_add₀ (by norm_num)]; linarith
                        have htri : |fp32ToRat c| - |fp32ToRat a * fp32ToRat b| ≤ |fp32ToRat a * fp32ToRat b + fp32ToRat c| := by
                          have := abs_sub_abs_le_abs_sub (fp32ToRat c) (-(fp32ToRat a * fp32ToRat b))
                          simpa [abs_neg, add_comm] using this
                        have hpow25 : (2 : ℚ) ^ (fp32Exp c - 24 + 25) = (2 : ℚ) * (2 : ℚ) ^ (fp32Exp c) := by
                          rw [show fp32Exp c - 24 + 25 = 1 + fp32Exp c by omega, zpow_add₀ (by norm_num), zpow_one]
                        have hposC : (0 : ℚ) < (2 : ℚ) ^ (fp32Exp c) := zpow_pos (by norm_num) _
                        have hnum : (2 : ℚ) ≤ (2 : ℚ) ^ (23 : Int) - (2 : ℚ) ^ (18 : Int) := by norm_num
                        nlinarith
                    have hcol := fp32RoundRneRat_stickyCollapse (zs := false)
                      (by rcases (by omega : spN = 0 ∨ spN = 1) with s2 | s2 <;> simp [s2])
                      hδ0 hδ1 (by have := (fp32Exp_bounds hcFin).2; omega) hres
                    rw [hcol]; congr 1
                    have heq25 : ((ecOff - 25 : Nat) : Int) - 300 = fp32Exp c - 24 - 1 := by omega
                    rw [heq25]; simp only [aValN, bValN, spStN, hr0, ↓reduceIte]
                    push_cast; rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s1 | s1 <;>
                      rcases (by omega : spN = 0 ∨ spN = 1) with s2 | s2 <;>
                      (simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                -- Dispatch on `same_s`
                obtain ⟨_, mS, _, hMS, hPS, hBrCase⟩ := hBrCase.letValue_inv
                obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
                obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
                have hresS : out = fp32FmaRneSpec a b c ∧ mS = h := by
                  by_cases hsame : spN = fp32Sign c
                  · have hne0s : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                    simp only [hne0s, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                      pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                    rcases hSelS with ⟨rfl, rfl⟩
                    obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                    obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                    obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sc") rfl)
                      (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "b_val") rfl))
                      (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ec_off") rfl) (evalTo_lit 25))
                      (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                      (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                    subst mR'; simp only [instanceName_plain_some, hEcSub25, ← Nat.cast_add] at hFR
                    obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound (fp32Sign_lt c) (by omega) (by omega)
                      (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                    subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                    obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                    refine ⟨?_, hmS⟩
                    unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq, hsame]
                    have hcomb : ((if fp32Sign c = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                        (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (bValN : ℚ)) * (2 : ℚ) ^ (((ecOff - 25 : Nat) : Int) - 300) =
                        (if fp32Sign c = 1 then (-1 : ℚ) else 1) * ((aValN + bValN : Nat) : ℚ) * (2 : ℚ) ^ (((ecOff - 25 : Nat) : Int) - 300) := by
                      push_cast; ring
                    rw [hcomb]; exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                  · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                      matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                      bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                    rcases hSelS with ⟨rfl, rfl⟩
                    obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                    obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                    obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sc") rfl)
                      (evalArgsTo_cons (evalTo_var (n := "a_val") rfl) (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                      (evalArgsTo_cons (evalTo_var (n := "b_val") rfl) (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ec_off") rfl) (evalTo_lit 25))
                      (evalArgsTo_cons (evalTo_var (n := "neg_d") rfl) (evalArgsTo_cons (evalTo_var (n := "so") rfl)
                      (evalArgsTo_cons (evalTo_var (n := "eo") rfl) (evalArgsTo_cons (evalTo_var (n := "fo") rfl)
                        evalArgsTo_nil))))))))) vsR mR' hAR
                    subst mR'; simp only [instanceName_plain_some, hEcSub25] at hFR
                    obtain ⟨hRnd, rfl, hmR⟩ := check_opp_sign_1limb_eval_sound (fp32Sign_lt c) hspLt (Ne.symm hsame)
                      haValPos (by omega) hbValPos (by omega) (by omega) (by omega)
                      (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false (fun _ => rfl) hFR
                    subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                    obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                    refine ⟨?_, hmS⟩
                    unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq]
                    exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                obtain ⟨hEq, rfl⟩ := hresS
                rw [matchPattern_wildcard] at hPS; cases hPS
                obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
                exact ⟨hEq, hmCase⟩
              · have hne1 : ¬ ((1 : F) = caseF) := Ne.symm hc1
                by_cases hc2 : caseF = 2
                · -- Case 2: Exact 1-limb (`0 ≤ Ec - Ep ≤ 29`)
                  subst hc2
                  simp only [hne0, hne1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                    ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                    Option.some.injEq, Prod.mk.injEq] at hSelCase
                  rcases hSelCase with ⟨rfl, rfl⟩
                  have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ec_off") rfl) (evalTo_var (n := "ep_off") rfl)) hBrCase
                  obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
                  obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
                  obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) vs1 m1'' hA1
                  subst m1''; simp only [instanceName_plain_some] at hF1
                  obtain ⟨dN, hd56, hdF, rfl, hm1'⟩ := check_u56_eval_sound hF1
                  subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
                  obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
                  obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
                  obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 29) evalArgsTo_nil)) vs2 m2'' hA2
                  subst m2''; simp only [instanceName_plain_some, hdF] at hF2
                  obtain ⟨hd29, rfl, hm2'⟩ := check_le_u56_eval_sound (yn := 29) (by omega) (by omega) hF2
                  subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
                  have hmod := modulus_eq
                  have hdNat : epOff + dN = ecOff := natCast_inj (by omega) (by omega) (by push_cast; linear_combination -hdF)
                  obtain ⟨aV, m3', _, hC3, hM3', hBrCase⟩ := hBrCase.letValue_inv
                  obtain ⟨lx, ry, my, hL, hR, hop⟩ := hC3.binary_inv
                  obtain ⟨rfl, hmL⟩ := evalTo_var (n := "mc") rfl lx my hL; subst my
                  obtain ⟨vsP, mP', hAP, hFP⟩ := hR.call_inv
                  obtain ⟨rfl, hmP'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) vsP mP' hAP
                  subst mP'; simp only [instanceName_plain_some, hdF] at hFP
                  obtain ⟨kP, hkP64, hkPEq, rfl, hm3'⟩ := pow2_u6_eval_sound hFP
                  have hkPE : kP = dN := (natCast_inj (by omega) (by omega) hkPEq).symm
                  subst kP; subst m3'
                  simp only [evalBinOp, Except.ok.injEq] at hop; subst aV
                  rw [matchPattern_bind] at hM3'; cases hM3'
                  set aValN : Nat := fp32Sig c * 2 ^ dN
                  have haValF : (fp32Sig c : F) * ((2 ^ dN : Nat) : F) = (aValN : F) := by push_cast [aValN]; ring
                  have haValPos : 0 < aValN := Nat.mul_pos hmcPos (Nat.two_pow_pos dN)
                  have haValLt : aValN < 2 ^ 53 := by
                    have h2 : 2 ^ dN ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hd29
                    calc fp32Sig c * 2 ^ dN < 2 ^ 24 * 2 ^ dN := Nat.mul_lt_mul_of_pos_right hmcLt (Nat.two_pow_pos dN)
                      _ ≤ 2 ^ 24 * 2 ^ 29 := Nat.mul_le_mul_left _ h2
                      _ = 2 ^ 53 := by norm_num
                  have hratEq : fp32ToRat a * fp32ToRat b + fp32ToRat c =
                      ((if fp32Sign c = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                       (if spN = 1 then (-1 : ℚ) else 1) * (mpN : ℚ)) * (2 : ℚ) ^ ((epOff : Int) - 300) := by
                    rw [hpRat, hcRat, show (ecOff : Int) - 300 = (dN : Int) + ((epOff : Int) - 300) by omega,
                      zpow_add₀ (by norm_num), zpow_natCast]
                    push_cast [aValN]; ring
                  obtain ⟨_, mS, _, hMS, hPS, hBrCase⟩ := hBrCase.letValue_inv
                  obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
                  obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
                  have hresS : out = fp32FmaRneSpec a b c ∧ mS = h := by
                    by_cases hsame : spN = fp32Sign c
                    · have hne0s : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                      simp only [hne0s, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                        pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                      rcases hSelS with ⟨rfl, rfl⟩
                      obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                      obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                      obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sc") rfl)
                        (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "mp") rfl))
                        (evalArgsTo_cons (evalTo_var (n := "ep_off") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                      subst mR'; simp only [instanceName_plain_some, haValF, ← Nat.cast_add] at hFR
                      obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound (fp32Sign_lt c) (by omega) (by omega)
                        (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                      subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                      obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                      refine ⟨?_, hmS⟩
                      unfold fp32FmaRneSpec; rw [hzsFalse, hratEq, hsame]
                      have hcomb : ((if fp32Sign c = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                          (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (mpN : ℚ)) * (2 : ℚ) ^ ((epOff : Int) - 300) =
                          (if fp32Sign c = 1 then (-1 : ℚ) else 1) * ((aValN + mpN : Nat) : ℚ) * (2 : ℚ) ^ ((epOff : Int) - 300) := by
                        push_cast; ring
                      rw [hcomb]; exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                    · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                        matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                        bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                      rcases hSelS with ⟨rfl, rfl⟩
                      obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                      obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                      obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sc") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "a_val") rfl) (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "mp") rfl) (evalArgsTo_cons (evalTo_var (n := "ep_off") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "neg_d") rfl) (evalArgsTo_cons (evalTo_var (n := "so") rfl)
                        (evalArgsTo_cons (evalTo_var (n := "eo") rfl) (evalArgsTo_cons (evalTo_var (n := "fo") rfl)
                          evalArgsTo_nil))))))))) vsR mR' hAR
                      subst mR'; simp only [instanceName_plain_some, haValF] at hFR
                      obtain ⟨hRnd, rfl, hmR⟩ := check_opp_sign_1limb_eval_sound (fp32Sign_lt c) hspLt (Ne.symm hsame)
                        haValPos (by omega) hmpPos (by omega) (by omega) (by omega)
                        (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false (fun _ => rfl) hFR
                      subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                      obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                      refine ⟨?_, hmS⟩
                      unfold fp32FmaRneSpec; rw [hzsFalse, hratEq]
                      exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                  obtain ⟨hEq, rfl⟩ := hresS
                  rw [matchPattern_wildcard] at hPS; cases hPS
                  obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
                  exact ⟨hEq, hmCase⟩
                · have hne2 : ¬ ((2 : F) = caseF) := Ne.symm hc2
                  by_cases hc3 : caseF = 3
                  · -- Case 3: Exact 1-limb (`1 ≤ Ep - Ec ≤ 5`)
                    subst hc3
                    simp only [hne0, hne1, hne2, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                      ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                      Option.some.injEq, Prod.mk.injEq] at hSelCase
                    rcases hSelCase with ⟨rfl, rfl⟩
                    have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_var (n := "ec_off") rfl)) hBrCase
                    obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
                    obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
                    obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_lit 1) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vs1 m1'' hA1
                    subst m1''; simp only [instanceName_plain_some] at hF1
                    have bodyC1 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF1
                    dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC1
                    obtain ⟨vsU1, mU1, hAU1, hFU1⟩ := bodyC1.call_inv
                    obtain ⟨rfl, hmU1⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU1 mU1 hAU1
                    subst mU1; simp only [instanceName_plain_some] at hFU1
                    obtain ⟨d1, hd1, hd1Eq, rfl, hm1'⟩ := check_u56_eval_sound hFU1
                    subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
                    obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
                    obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
                    obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 5) evalArgsTo_nil)) vs2 m2'' hA2
                    subst m2''; simp only [instanceName_plain_some] at hF2
                    have bodyC2 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF2
                    dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC2
                    obtain ⟨vsU2, mU2, hAU2, hFU2⟩ := bodyC2.call_inv
                    obtain ⟨rfl, hmU2⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU2 mU2 hAU2
                    subst mU2; simp only [instanceName_plain_some] at hFU2
                    obtain ⟨d2, hd2, hd2Eq, rfl, hm2'⟩ := check_u56_eval_sound hFU2
                    subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
                    have hmod := modulus_eq
                    have hdBnd : 1 + d1 + d2 = 5 ∧ ecOff + (1 + d1) = epOff := by
                      have hsumF : ((1 + d1 + d2 : Nat) : F) = (5 : F) := by push_cast; linear_combination -hd1Eq - hd2Eq
                      have hsumN : 1 + d1 + d2 = 5 := natCast_inj (by omega) (by decide) hsumF
                      have hdifF : ((ecOff + (1 + d1) : Nat) : F) = (epOff : F) := by push_cast; linear_combination -hd1Eq
                      exact ⟨hsumN, natCast_inj (by omega) (by omega) hdifF⟩
                    set dN : Nat := 1 + d1
                    have hdF : (epOff : F) - (ecOff : F) = (dN : F) := by rw [← hdBnd.2]; push_cast; ring
                    obtain ⟨aV, m3', _, hC3, hM3', hBrCase⟩ := hBrCase.letValue_inv
                    obtain ⟨lx, ry, my, hL, hR, hop⟩ := hC3.binary_inv
                    obtain ⟨rfl, hmL⟩ := evalTo_var (n := "mp") rfl lx my hL; subst my
                    obtain ⟨vsP, mP', hAP, hFP⟩ := hR.call_inv
                    obtain ⟨rfl, hmP'⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil) vsP mP' hAP
                    subst mP'; simp only [instanceName_plain_some, hdF] at hFP
                    obtain ⟨kP, hkP64, hkPEq, rfl, hm3'⟩ := pow2_u6_eval_sound hFP
                    have hkPE : kP = dN := (natCast_inj (by omega) (by omega) hkPEq).symm
                    subst kP; subst m3'
                    simp only [evalBinOp, Except.ok.injEq] at hop; subst aV
                    rw [matchPattern_bind] at hM3'; cases hM3'
                    set aValN : Nat := mpN * 2 ^ dN
                    have haValF : (mpN : F) * ((2 ^ dN : Nat) : F) = (aValN : F) := by push_cast [aValN]; ring
                    have haValPos : 0 < aValN := Nat.mul_pos hmpPos (Nat.two_pow_pos dN)
                    have haValLt : aValN < 2 ^ 53 := by
                      have h2 : 2 ^ dN ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
                      calc mpN * 2 ^ dN < 2 ^ 48 * 2 ^ dN := Nat.mul_lt_mul_of_pos_right hmpLt (Nat.two_pow_pos dN)
                        _ ≤ 2 ^ 48 * 2 ^ 5 := Nat.mul_le_mul_left _ h2
                        _ = 2 ^ 53 := by norm_num
                    have hratEq : fp32ToRat a * fp32ToRat b + fp32ToRat c =
                        ((if spN = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                         (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ)) * (2 : ℚ) ^ ((ecOff : Int) - 300) := by
                      rw [hpRat, hcRat, show (epOff : Int) - 300 = (dN : Int) + ((ecOff : Int) - 300) by omega,
                        zpow_add₀ (by norm_num), zpow_natCast]
                      push_cast [aValN]; ring
                    obtain ⟨_, mS, _, hMS, hPS, hBrCase⟩ := hBrCase.letValue_inv
                    obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
                    obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
                    have hresS : out = fp32FmaRneSpec a b c ∧ mS = h := by
                      by_cases hsame : spN = fp32Sign c
                      · have hne0s : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                        simp only [hne0s, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                          pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                        rcases hSelS with ⟨rfl, rfl⟩
                        obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                        obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                        obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                          (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "mc") rfl))
                          (evalArgsTo_cons (evalTo_var (n := "ec_off") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                        subst mR'; simp only [instanceName_plain_some, haValF, ← Nat.cast_add] at hFR
                        obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hspLt (by omega) (by omega)
                          (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                        subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                        obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                        refine ⟨?_, hmS⟩
                        unfold fp32FmaRneSpec; rw [hzsFalse, hratEq, ← hsame]
                        have hcomb : ((if spN = 1 then (-1 : ℚ) else 1) * (aValN : ℚ) +
                            (if spN = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ)) * (2 : ℚ) ^ ((ecOff : Int) - 300) =
                            (if spN = 1 then (-1 : ℚ) else 1) * ((aValN + fp32Sig c : Nat) : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) := by
                          push_cast; ring
                        rw [hcomb]; exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                      · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                          matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                          bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                        rcases hSelS with ⟨rfl, rfl⟩
                        obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                        obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                        obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "a_val") rfl) (evalArgsTo_cons (evalTo_var (n := "sc") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "mc") rfl) (evalArgsTo_cons (evalTo_var (n := "ec_off") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "neg_d") rfl) (evalArgsTo_cons (evalTo_var (n := "so") rfl)
                          (evalArgsTo_cons (evalTo_var (n := "eo") rfl) (evalArgsTo_cons (evalTo_var (n := "fo") rfl)
                            evalArgsTo_nil))))))))) vsR mR' hAR
                        subst mR'; simp only [instanceName_plain_some, haValF] at hFR
                        obtain ⟨hRnd, rfl, hmR⟩ := check_opp_sign_1limb_eval_sound hspLt (fp32Sign_lt c) hsame
                          haValPos (by omega) hmcPos (by omega) (by omega) (by omega)
                          (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false (fun _ => rfl) hFR
                        subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                        obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                        refine ⟨?_, hmS⟩
                        unfold fp32FmaRneSpec; rw [hzsFalse, hratEq]
                        exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                    obtain ⟨hEq, rfl⟩ := hresS
                    rw [matchPattern_wildcard] at hPS; cases hPS
                    obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
                    exact ⟨hEq, hmCase⟩
                  · have hne3 : ¬ ((3 : F) = caseF) := Ne.symm hc3
                    by_cases hc4 : caseF = 4
                    · -- Case 4: Mid-P sticky (`6 ≤ Ep - Ec ≤ 26`)
                      subst hc4
                      simp only [hne0, hne1, hne2, hne3, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                        ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                        Option.some.injEq, Prod.mk.injEq] at hSelCase
                      rcases hSelCase with ⟨rfl, rfl⟩
                      have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_var (n := "ec_off") rfl)) hBrCase
                      obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
                      obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_lit 6) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vs1 m1'' hA1
                      subst m1''; simp only [instanceName_plain_some] at hF1
                      have bodyC1 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF1
                      dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC1
                      obtain ⟨vsU1, mU1, hAU1, hFU1⟩ := bodyC1.call_inv
                      obtain ⟨rfl, hmU1⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU1 mU1 hAU1
                      subst mU1; simp only [instanceName_plain_some] at hFU1
                      obtain ⟨d1, hd1, hd1Eq, rfl, hm1'⟩ := check_u56_eval_sound hFU1
                      subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
                      obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
                      obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 26) evalArgsTo_nil)) vs2 m2'' hA2
                      subst m2''; simp only [instanceName_plain_some] at hF2
                      have bodyC2 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF2
                      dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC2
                      obtain ⟨vsU2, mU2, hAU2, hFU2⟩ := bodyC2.call_inv
                      obtain ⟨rfl, hmU2⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU2 mU2 hAU2
                      subst mU2; simp only [instanceName_plain_some] at hFU2
                      obtain ⟨d2, hd2, hd2Eq, rfl, hm2'⟩ := check_u56_eval_sound hFU2
                      subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
                      have hmod := modulus_eq
                      have hdBnd : 6 + d1 + d2 = 26 ∧ ecOff + (6 + d1) = epOff := by
                        have hsumF : ((6 + d1 + d2 : Nat) : F) = (26 : F) := by push_cast; linear_combination -hd1Eq - hd2Eq
                        have hsumN : 6 + d1 + d2 = 26 := natCast_inj (by omega) (by decide) hsumF
                        have hdifF : ((ecOff + (6 + d1) : Nat) : F) = (epOff : F) := by push_cast; linear_combination -hd1Eq
                        exact ⟨hsumN, natCast_inj (by omega) (by omega) hdifF⟩
                      set dN : Nat := 6 + d1
                      set kN : Nat := dN - 3
                      have hdF : (epOff : F) - (ecOff : F) = (dN : F) := by rw [← hdBnd.2]; push_cast; ring
                      have hkF : (dN : F) - 3 = (kN : F) := by rw [Nat.cast_sub (by omega : 3 ≤ dN)]; norm_num
                      have hBrCase := step_let_bind (nm := "k") (v := .field (kN : F))
                        (by rw [← hkF, ← hdF]; exact evalTo_sub (evalTo_var (n := "d") rfl) (evalTo_lit 3)) hBrCase
                      obtain ⟨pkV, m3', _, hC3, hM3', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs3, m3'', hA3, hF3⟩ := hC3.call_inv
                      obtain ⟨rfl, hm3''⟩ := (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil) vs3 m3'' hA3
                      subst m3''; simp only [instanceName_plain_some] at hF3
                      obtain ⟨kP, hkP64, hkPEq, rfl, hm3'⟩ := pow2_u6_eval_sound hF3
                      have hkPE : kP = kN := (natCast_inj (by omega) (by omega) hkPEq).symm
                      subst hkPE; subst m3'; rw [matchPattern_bind] at hM3'; cases hM3'
                      -- hint [c_hi, c_rem]
                      obtain ⟨cV, m4', _, hHintC, hM4', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨_, cC, hKeyC, hTypC, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHintC
                      obtain ⟨_, hm4'⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 6)
                        (evalArgsTo_cons (evalTo_var (n := "mc") rfl) (evalArgsTo_cons (evalTo_var (n := "k") rfl) evalArgsTo_nil)))) _ m4' hKeyC
                      subst m4'
                      obtain ⟨cs, hlen2c, hcVal⟩ := constant_typed_field_tuple (n := 2)
                        (by simpa [Generic.Source.world, Generic.sourceWorld, Generic.Ty.toCore] using hTypC)
                      rcases cs with _ | ⟨cHiF, _ | ⟨cRemF, _ | _⟩⟩
                      all_goals simp at hlen2c
                      simp only [hcVal, List.map_cons, List.map_nil] at hM4'
                      have hpatC : W.matchPattern [] h (.array [.bind "c_hi", .bind "c_rem"]) (.tuple [.field cHiF, .field cRemF]) =
                          .ok (some [("c_hi", .field cHiF), ("c_rem", .field cRemF)]) := by
                        simp [World.matchPattern, matchPatternWith, matchListWith]
                      rw [hpatC] at hM4'; cases hM4'
                      obtain ⟨_, m5', _, hC5, hM5', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs5, m5'', hA5, hF5⟩ := hC5.call_inv
                      obtain ⟨rfl, hm5''⟩ := (evalArgsTo_cons (evalTo_var (n := "c_hi") rfl) evalArgsTo_nil) vs5 m5'' hA5
                      subst m5''; simp only [instanceName_plain_some] at hF5
                      obtain ⟨cHi, hcHi56, rfl, rfl, hm5'⟩ := check_u56_eval_sound hF5
                      subst m5'; rw [matchPattern_wildcard] at hM5'; cases hM5'
                      obtain ⟨_, m6', _, hC6, hM6', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs6, m6'', hA6, hF6⟩ := hC6.call_inv
                      obtain ⟨v60, vs61, m6a, rfl, hE60, hA61⟩ := hA6.cons_inv
                      obtain ⟨rfl, hm6a⟩ := evalTo_var (n := "c_hi") rfl v60 m6a hE60; subst m6a
                      obtain ⟨v61, vs62, m6b, rfl, hE61, hA62⟩ := hA61.cons_inv
                      obtain ⟨vs6p, m6p, hA6p, hF6p⟩ := hE61.call_inv
                      obtain ⟨rfl, hm6p⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_lit 24) (evalTo_var (n := "k") rfl)) evalArgsTo_nil) vs6p m6p hA6p
                      subst m6p; simp only [instanceName_plain_some] at hF6p
                      rw [show (24 : F) - (kN : F) = ((24 - kN : Nat) : F) by rw [Nat.cast_sub (by omega : kN ≤ 24)]; norm_num] at hF6p
                      obtain ⟨k24, hk24, hk24Eq, rfl, hm6b⟩ := pow2_u6_eval_sound hF6p
                      have hk24E : k24 = 24 - kN := (natCast_inj (by omega) (by omega) hk24Eq).symm
                      subst hk24E; subst m6b
                      obtain ⟨rfl, hm6''⟩ := hA62.nil_inv; subst m6''
                      simp only [instanceName_plain_some] at hF6
                      obtain ⟨hcHiLt, rfl, hm6'⟩ := check_lt_u56_eval_sound hcHi56 (Nat.pow_le_pow_right (by omega) (by omega)) hF6
                      subst m6'; rw [matchPattern_wildcard] at hM6'; cases hM6'
                      obtain ⟨_, m7', _, hC7, hM7', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs7, m7'', hA7, hF7⟩ := hC7.call_inv
                      obtain ⟨rfl, hm7''⟩ := (evalArgsTo_cons (evalTo_var (n := "c_rem") rfl) evalArgsTo_nil) vs7 m7'' hA7
                      subst m7''; simp only [instanceName_plain_some] at hF7
                      obtain ⟨cRem, hcRem56, rfl, rfl, hm7'⟩ := check_u56_eval_sound hF7
                      subst m7'; rw [matchPattern_wildcard] at hM7'; cases hM7'
                      obtain ⟨_, m8', _, hC8, hM8', hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨vs8, m8'', hA8, hF8⟩ := hC8.call_inv
                      obtain ⟨rfl, hm8''⟩ := (evalArgsTo_cons (evalTo_var (n := "c_rem") rfl) (evalArgsTo_cons (evalTo_var (n := "pk") rfl) evalArgsTo_nil)) vs8 m8'' hA8
                      subst m8''; simp only [instanceName_plain_some] at hF8
                      obtain ⟨hcRemLt, rfl, hm8'⟩ := check_lt_u56_eval_sound hcRem56 (Nat.pow_le_pow_right (by omega) (by omega)) hF8
                      subst m8'; rw [matchPattern_wildcard] at hM8'; cases hM8'
                      obtain ⟨hSplitF, hBrCase⟩ := step_assertEq (evalTo_var (n := "mc") rfl)
                        (evalTo_add (evalTo_mul (evalTo_var (n := "c_hi") rfl) (evalTo_var (n := "pk") rfl)) (evalTo_var (n := "c_rem") rfl)) hBrCase
                      have hSplitNat : fp32Sig c = cHi * 2 ^ kN + cRem := by
                        have hlt : cHi * 2 ^ kN + cRem < 2 ^ 24 := by
                          have h1 : cHi + 1 ≤ 2 ^ (24 - kN) := by omega
                          calc cHi * 2 ^ kN + cRem < cHi * 2 ^ kN + 2 ^ kN := Nat.add_lt_add_left hcRemLt _
                            _ = (cHi + 1) * 2 ^ kN := by ring
                            _ ≤ 2 ^ (24 - kN) * 2 ^ kN := Nat.mul_le_mul_right _ h1
                            _ = 2 ^ 24 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
                        exact natCast_inj (by omega) (by omega) (by simp only [Nat.cast_add, Nat.cast_mul]; exact hSplitF)
                      set scStN : Nat := if cRem = 0 then 0 else 1
                      have hscStF : 1 - (if (cRem : F) = 0 then (1 : F) else 0) = (scStN : F) := by
                        have hiff : (cRem : F) = 0 ↔ cRem = 0 := natCast_eq_zero_iff (by omega)
                        by_cases h0 : cRem = 0 <;> simp [scStN, h0, hiff]
                      have hBrCase := step_let_bind (nm := "sc_st") (v := .field (scStN : F))
                        (by rw [← hscStF]; exact evalTo_sub (evalTo_lit 1) (evalTo_call (evalArgsTo_cons (evalTo_var (n := "c_rem") rfl) evalArgsTo_nil)
                          (fun _ _ e => is_zero_eval_sound e))) hBrCase
                      set aValN : Nat := 16 * mpN
                      set bValN : Nat := 2 * cHi + scStN
                      have hBrCase := step_let_bind (nm := "a_val") (v := .field (aValN : F))
                        (by rw [show (aValN : F) = 16 * (mpN : F) by push_cast [aValN]; ring]
                            exact evalTo_mul (evalTo_lit 16) (evalTo_var (n := "mp") rfl)) hBrCase
                      have hBrCase := step_let_bind (nm := "b_val") (v := .field (bValN : F))
                        (by rw [show (bValN : F) = 2 * (cHi : F) + (scStN : F) by push_cast [bValN]; ring]
                            exact evalTo_add (evalTo_mul (evalTo_lit 2) (evalTo_var (n := "c_hi") rfl)) (evalTo_var (n := "sc_st") rfl)) hBrCase
                      have hmpGe23 : 2 ^ 23 ≤ mpN := fma_mp_ge_2pow23 hza hzb (by omega)
                      have hcHiLt21 : cHi < 2 ^ 21 := lt_of_lt_of_le hcHiLt (Nat.pow_le_pow_right (by omega) (by omega))
                      have hbValLt : bValN < 2 ^ 22 + 1 := by unfold bValN scStN; split <;> omega
                      have haGtB : bValN < aValN := by unfold aValN; omega
                      have hEpSub4 : (epOff : F) - 4 = ((epOff - 4 : Nat) : F) := by rw [Nat.cast_sub (by omega)]; norm_num
                      have hStickyEq : ∀ (nEff : Nat),
                          nEff = (if spN = fp32Sign c then aValN + bValN else aValN - bValN) →
                          fp32RoundRneRat (fp32ToRat a * fp32ToRat b + fp32ToRat c) false =
                            fp32RoundRneRat ((if spN = 1 then (-1 : ℚ) else 1) * (nEff : ℚ) *
                              (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300)) false := by
                        intro nEff hnEff
                        set ep : Int := (epOff : Int) - 300
                        by_cases hepOvf : 107 ≤ ep
                        · -- Both exact sum and sticky sum strictly exceed `2^128` -> both equal `fp32Pack spN 255 0`!
                          have h1 : (2 : ℚ) ^ (128 : Int) ≤ (nEff : ℚ) * (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300) := by
                            have hnGe : (2 ^ 26 : ℚ) ≤ (nEff : ℚ) := by
                              have : 2 ^ 26 ≤ nEff := by rw [hnEff]; unfold aValN; split <;> omega
                              exact_mod_cast this
                            have hpow : (2 : ℚ) ^ (103 : Int) ≤ (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300) :=
                              zpow_le_zpow_right₀ (by norm_num) (by omega)
                            have h2 : (2 : ℚ) ^ (128 : Int) ≤ (2 ^ 26 : ℚ) * (2 : ℚ) ^ (103 : Int) := by norm_num
                            nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (103 : Int)]
                          have hrhs := fp32RoundRneRat_hugeOverflow (zeroSign := false) hspLt h1
                          rw [hrhs]
                          have habsC : |fp32ToRat c| < (2 : ℚ) ^ (128 : Int) := by
                            rw [fp32ToRat_abs]
                            have h1' : (fp32Sig c : ℚ) < (2 : ℚ) ^ (24 : Int) := by exact_mod_cast hmcLt
                            have h2' : (2 : ℚ) ^ (fp32Exp c) ≤ (2 : ℚ) ^ (104 : Int) :=
                              zpow_le_zpow_right₀ (by norm_num) (fp32Exp_bounds hcFin).2
                            have h3' : (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ (104 : Int) = (2 : ℚ) ^ (128 : Int) := by norm_num
                            nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (fp32Exp c)]
                          have hpBig : (2 : ℚ) ^ (130 : Int) ≤ (mpN : ℚ) * (2 : ℚ) ^ ep := by
                            have h1' : (2 : ℚ) ^ (23 : Int) ≤ (mpN : ℚ) := by exact_mod_cast hmpGe23
                            have h2' : (2 : ℚ) ^ (107 : Int) ≤ (2 : ℚ) ^ ep := zpow_le_zpow_right₀ (by norm_num) hepOvf
                            have h3' : (2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ (107 : Int) = (2 : ℚ) ^ (130 : Int) := by norm_num
                            nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (107 : Int)]
                          have hsum_sign : (if fp32ToRat a * fp32ToRat b + fp32ToRat c < 0 then 1 else 0) = spN ∧
                              fp32ToRat a * fp32ToRat b + fp32ToRat c ≠ 0 ∧
                              fp32OvfThreshold ≤ |fp32ToRat a * fp32ToRat b + fp32ToRat c| := by
                            rw [hpRat]
                            have h2128 : (2 : ℚ) ^ (128 : Int) < (2 : ℚ) ^ (130 : Int) := by norm_num
                            have hovf2 : fp32OvfThreshold < (2 : ℚ) ^ (128 : Int) := by unfold fp32OvfThreshold; norm_num
                            rcases (by omega : spN = 0 ∨ spN = 1) with hs0 | hs1
                            · simp only [hs0, show ¬ (0 = 1) by omega, ↓reduceIte, one_mul]
                              have hlo : (2 : ℚ) ^ (128 : Int) < (mpN : ℚ) * (2 : ℚ) ^ ep + fp32ToRat c := by
                                have := neg_abs_le (fp32ToRat c); linarith
                              have hpos : 0 < (mpN : ℚ) * (2 : ℚ) ^ ep + fp32ToRat c := by linarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (128 : Int)]
                              refine ⟨by simp [not_lt.mpr (le_of_lt hpos)], ne_of_gt hpos, ?_⟩
                              rw [abs_of_pos hpos]; linarith
                            · simp only [hs1, ↓reduceIte, neg_mul, one_mul]
                              have hhi : (mpN : ℚ) * (2 : ℚ) ^ ep - fp32ToRat c > (2 : ℚ) ^ (128 : Int) := by
                                have := le_abs_self (fp32ToRat c); linarith
                              have hneg : -((mpN : ℚ) * (2 : ℚ) ^ ep) + fp32ToRat c < 0 := by linarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (128 : Int)]
                              refine ⟨by simp [hneg], ne_of_lt hneg, ?_⟩
                              rw [abs_of_neg hneg]; linarith
                          unfold fp32RoundRneRat
                          rw [ite_false_of hsum_sign.2.1]; dsimp only
                          rw [hsum_sign.1, ite_true_of hsum_sign.2.2]
                        · -- `ep ≤ 106` -> `eBase = ep - 3 ≤ 103`, apply exact `stickyCollapse`!
                          rw [hpRat, hcRat]
                          have hexpC : (ecOff : Int) - 300 = (ep - 3) - (kN : Int) := by omega
                          have hsum_decomp : (if spN = 1 then (-1 : ℚ) else 1) * (mpN : ℚ) * (2 : ℚ) ^ ep +
                              (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) =
                              (((if spN = 1 then (-1 : Int) else 1) * ((8 * mpN : Nat) : Int) +
                                (if fp32Sign c = 1 then (-1 : Int) else 1) * (cHi : Int) : Int) : ℚ) * (2 : ℚ) ^ (ep - 3) +
                              ((if fp32Sign c = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((cRem : ℚ) * (2 : ℚ) ^ ((ep - 3) - (kN : Int))) := by
                            rw [hSplitNat, hexpC]
                            have hcsLt := fp32Sign_lt c
                            have h8 : (2 : ℚ) ^ ep = (8 : ℚ) * (2 : ℚ) ^ (ep - 3) := by
                              rw [show ep = 3 + (ep - 3) by omega, zpow_add₀ (by norm_num)]; norm_num
                            have hkPow : (2 : ℚ) ^ ((ep - 3) - (kN : Int)) * (2 : ℚ) ^ kN = (2 : ℚ) ^ (ep - 3) := by
                              rw [zpow_sub₀ (by norm_num), zpow_natCast, div_mul_cancel₀ _ (by positivity)]
                            rw [h8]; push_cast
                            rcases (by omega : spN = 0 ∨ spN = 1) with s1 | s1 <;>
                              rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2
                            · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination (cHi : ℚ) * hkPow
                            · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination -(cHi : ℚ) * hkPow
                            · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; linear_combination (cHi : ℚ) * hkPow
                            · simp only [s1, s2, ↓reduceIte]; linear_combination -(cHi : ℚ) * hkPow
                          by_cases hr0 : cRem = 0
                          · rw [hsum_decomp, hr0]; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
                            congr 1
                            have heq4 : ((epOff - 4 : Nat) : Int) - 300 = ep - 4 := by omega
                            rw [heq4, show (2 : ℚ) ^ (ep - 3) = 2 * (2 : ℚ) ^ (ep - 4) by
                              rw [show ep - 3 = 1 + (ep - 4) by omega, zpow_add₀ (by norm_num), zpow_one], hnEff]
                            have hcsLt := fp32Sign_lt c
                            by_cases hsame : spN = fp32Sign c
                            · simp only [hsame, ↓reduceIte, aValN, bValN, scStN, hr0, Nat.add_zero]
                              push_cast; rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;>
                                (simp only [s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                            · simp only [hsame, ↓reduceIte]
                              rw [Nat.cast_sub (le_of_lt haGtB)]
                              simp only [aValN, bValN, scStN, hr0, ↓reduceIte, Nat.add_zero]
                              push_cast; rcases (by omega : spN = 0 ∨ spN = 1) with s1 | s1 <;>
                                rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2
                              · exact absurd (s1.trans s2.symm) hsame
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · exact absurd (s1.trans s2.symm) hsame
                          · rw [hsum_decomp]
                            have hδ0 : 0 < (cRem : ℚ) * (2 : ℚ) ^ ((ep - 3) - (kN : Int)) :=
                              mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) (zpow_pos (by norm_num) _)
                            have hδ1 : (cRem : ℚ) * (2 : ℚ) ^ ((ep - 3) - (kN : Int)) < (2 : ℚ) ^ (ep - 3) := by
                              rw [zpow_sub₀ (by norm_num), zpow_natCast, mul_div_assoc', div_lt_iff₀ (by positivity)]
                              have : (cRem : ℚ) < ((2 ^ kN : Nat) : ℚ) := by exact_mod_cast hcRemLt
                              rw [Nat.cast_pow, Nat.cast_ofNat] at this
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (ep - 3)]
                            have hres : (2 : ℚ) ^ ((ep - 3) + 25) ≤ |(((if spN = 1 then (-1 : Int) else 1) * ((8 * mpN : Nat) : Int) +
                                (if fp32Sign c = 1 then (-1 : Int) else 1) * (cHi : Int) : Int) : ℚ) * (2 : ℚ) ^ (ep - 3) +
                              ((if fp32Sign c = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((cRem : ℚ) * (2 : ℚ) ^ ((ep - 3) - (kN : Int)))| := by
                              rw [← hsum_decomp, ← hpRat, ← hcRat]
                              have habsP : (2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ ep ≤ |fp32ToRat a * fp32ToRat b| := by
                                have hs1 : |if spN = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
                                rw [hpRat, abs_mul, abs_mul, hs1, one_mul, abs_of_pos (Nat.cast_pos.mpr hmpPos), abs_of_pos (zpow_pos (by norm_num) _)]
                                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmpGe23) (le_of_lt (zpow_pos (by norm_num) _))
                              have habsC : |fp32ToRat c| < (2 : ℚ) ^ (18 : Int) * (2 : ℚ) ^ ep := by
                                rw [fp32ToRat_abs]
                                have h1' : (fp32Sig c : ℚ) * (2 : ℚ) ^ (fp32Exp c) < (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ (fp32Exp c) :=
                                  mul_lt_mul_of_pos_right (by exact_mod_cast hmcLt) (zpow_pos (by norm_num) _)
                                rw [← zpow_add₀ (by norm_num)] at h1'
                                have h2' : (2 : ℚ) ^ ((24 : Int) + fp32Exp c) ≤ (2 : ℚ) ^ ((18 : Int) + ep) :=
                                  zpow_le_zpow_right₀ (by norm_num) (by omega)
                                rw [← zpow_add₀ (by norm_num)]; linarith
                              have htri : |fp32ToRat a * fp32ToRat b| - |fp32ToRat c| ≤ |fp32ToRat a * fp32ToRat b + fp32ToRat c| := by
                                have := abs_sub_abs_le_abs_sub (fp32ToRat a * fp32ToRat b) (-(fp32ToRat c))
                                simpa [abs_neg] using this
                              have hpow22 : (2 : ℚ) ^ ((ep - 3) + 25) = (2 : ℚ) ^ (22 : Int) * (2 : ℚ) ^ ep := by
                                rw [← zpow_add₀ (by norm_num)]; congr 1; omega
                              have hnum : (2 : ℚ) ^ (22 : Int) ≤ (2 : ℚ) ^ (23 : Int) - (2 : ℚ) ^ (18 : Int) := by norm_num
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) ep]
                            have hcsLt := fp32Sign_lt c
                            have hcol := fp32RoundRneRat_stickyCollapse (zs := false)
                              (by rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;> simp [s2])
                              hδ0 hδ1 (by omega) (Or.inr hres)
                            rw [hcol]; congr 1
                            have heq4 : ((epOff - 4 : Nat) : Int) - 300 = (ep - 3) - 1 := by omega
                            rw [heq4, hnEff]
                            by_cases hsame : spN = fp32Sign c
                            · simp only [hsame, ↓reduceIte, aValN, bValN, scStN, hr0]
                              push_cast; rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;>
                                (simp only [s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                            · simp only [hsame, ↓reduceIte]
                              rw [Nat.cast_sub (le_of_lt haGtB)]
                              simp only [aValN, bValN, scStN, hr0, ↓reduceIte]
                              push_cast; rcases (by omega : spN = 0 ∨ spN = 1) with s1 | s1 <;>
                                rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2
                              · exact absurd (s1.trans s2.symm) hsame
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · exact absurd (s1.trans s2.symm) hsame
                      obtain ⟨_, mS, _, hMS, hPS, hBrCase⟩ := hBrCase.letValue_inv
                      obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
                      obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
                      have hresS : out = fp32FmaRneSpec a b c ∧ mS = h := by
                        by_cases hsame : spN = fp32Sign c
                        · have hne0s : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                          simp only [hne0s, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                            pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                          rcases hSelS with ⟨rfl, rfl⟩
                          obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                          obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                          obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                            (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "b_val") rfl))
                            (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_lit 4))
                            (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                            (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                          subst mR'; simp only [instanceName_plain_some, hEpSub4, ← Nat.cast_add] at hFR
                          obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hspLt (by unfold aValN; omega) (by unfold aValN; omega)
                            (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                          subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                          obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                          refine ⟨?_, hmS⟩
                          unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq (aValN + bValN) (by simp [hsame])]
                          exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                        · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                            matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                            bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                          rcases hSelS with ⟨rfl, rfl⟩
                          obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                          obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                          obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                            (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "a_val") rfl) (evalTo_var (n := "b_val") rfl))
                            (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_lit 4))
                            (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                            (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                          subst mR'
                          have hsubF : (aValN : F) - (bValN : F) = ((aValN - bValN : Nat) : F) := by rw [Nat.cast_sub (le_of_lt haGtB)]
                          simp only [instanceName_plain_some, hEpSub4, hsubF] at hFR
                          obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hspLt (by omega) (by unfold aValN; omega)
                            (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                          subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                          obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                          refine ⟨?_, hmS⟩
                          unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq (aValN - bValN) (by simp [hsame])]
                          exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                      obtain ⟨hEq, rfl⟩ := hresS
                      rw [matchPattern_wildcard] at hPS; cases hPS
                      obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
                      exact ⟨hEq, hmCase⟩
                    · have hne4 : ¬ ((4 : F) = caseF) := Ne.symm hc4
                      by_cases hc5 : caseF = 5
                      · -- Case 5: Far-P sticky (`Ep - Ec ≥ 27`)
                        subst hc5
                        simp only [hne0, hne1, hne2, hne3, hne4, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                          ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
                          Option.some.injEq, Prod.mk.injEq] at hSelCase
                        rcases hSelCase with ⟨rfl, rfl⟩
                        have hBrCase := step_let_bind (nm := "d") (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_var (n := "ec_off") rfl)) hBrCase
                        obtain ⟨_, m1', _, hC1, hM1', hBrCase⟩ := hBrCase.letValue_inv
                        obtain ⟨vs1, m1'', hA1, hF1⟩ := hC1.call_inv
                        obtain ⟨rfl, hm1''⟩ := (evalArgsTo_cons (evalTo_lit 27) (evalArgsTo_cons (evalTo_var (n := "d") rfl) evalArgsTo_nil)) vs1 m1'' hA1
                        subst m1''; simp only [instanceName_plain_some] at hF1
                        have bodyC1 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF1
                        dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC1
                        obtain ⟨vsU1, mU1, hAU1, hFU1⟩ := bodyC1.call_inv
                        obtain ⟨rfl, hmU1⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU1 mU1 hAU1
                        subst mU1; simp only [instanceName_plain_some] at hFU1
                        obtain ⟨d1, hd1, hd1Eq, rfl, hm1'⟩ := check_u56_eval_sound hFU1
                        subst m1'; rw [matchPattern_wildcard] at hM1'; cases hM1'
                        obtain ⟨_, m2', _, hC2, hM2', hBrCase⟩ := hBrCase.letValue_inv
                        obtain ⟨vs2, m2'', hA2, hF2⟩ := hC2.call_inv
                        obtain ⟨rfl, hm2''⟩ := (evalArgsTo_cons (evalTo_var (n := "d") rfl) (evalArgsTo_cons (evalTo_lit 357) evalArgsTo_nil)) vs2 m2'' hA2
                        subst m2''; simp only [instanceName_plain_some] at hF2
                        have bodyC2 := EvalFn.function_inv find_check_le_u56 (by decide +kernel) hF2
                        dsimp only [Emitted.Fp32Hinted.check_le_u56] at bodyC2
                        obtain ⟨vsU2, mU2, hAU2, hFU2⟩ := bodyC2.call_inv
                        obtain ⟨rfl, hmU2⟩ := (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "y") rfl) (evalTo_var (n := "x") rfl)) evalArgsTo_nil) vsU2 mU2 hAU2
                        subst mU2; simp only [instanceName_plain_some] at hFU2
                        obtain ⟨d2, hd2, hd2Eq, rfl, hm2'⟩ := check_u56_eval_sound hFU2
                        subst m2'; rw [matchPattern_wildcard] at hM2'; cases hM2'
                        have hmod := modulus_eq
                        have hdiff27 : ecOff + 27 ≤ epOff := by
                          have hsumF : ((27 + d1 + d2 : Nat) : F) = (357 : F) := by push_cast; linear_combination -hd1Eq - hd2Eq
                          have hsumN : 27 + d1 + d2 = 357 := natCast_inj (by omega) (by decide) hsumF
                          have hdifF : ((ecOff + 27 + d1 : Nat) : F) = (epOff : F) := by push_cast; linear_combination -hd1Eq
                          have hdifN : ecOff + 27 + d1 = epOff := natCast_inj (by omega) (by omega) hdifF
                          omega
                        set aValN : Nat := 16 * mpN
                        have hBrCase := step_let_bind (nm := "a_val") (v := .field (aValN : F))
                          (by rw [show (aValN : F) = 16 * (mpN : F) by push_cast [aValN]; ring]
                              exact evalTo_mul (evalTo_lit 16) (evalTo_var (n := "mp") rfl)) hBrCase
                        have hmpGe23 : 2 ^ 23 ≤ mpN := fma_mp_ge_2pow23 hza hzb (by omega)
                        have hEpSub4 : (epOff : F) - 4 = ((epOff - 4 : Nat) : F) := by rw [Nat.cast_sub (by omega)]; norm_num
                        have hStickyEq : ∀ (nEff : Nat),
                            nEff = (if spN = fp32Sign c then aValN + 1 else aValN - 1) →
                            fp32RoundRneRat (fp32ToRat a * fp32ToRat b + fp32ToRat c) false =
                              fp32RoundRneRat ((if spN = 1 then (-1 : ℚ) else 1) * (nEff : ℚ) *
                                (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300)) false := by
                          intro nEff hnEff
                          set ep : Int := (epOff : Int) - 300
                          by_cases hepOvf : 107 ≤ ep
                          · have h1 : (2 : ℚ) ^ (128 : Int) ≤ (nEff : ℚ) * (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300) := by
                              have hnGe : (2 ^ 26 : ℚ) ≤ (nEff : ℚ) := by
                                have : 2 ^ 26 ≤ nEff := by rw [hnEff]; unfold aValN; split <;> omega
                                exact_mod_cast this
                              have hpow : (2 : ℚ) ^ (103 : Int) ≤ (2 : ℚ) ^ (((epOff - 4 : Nat) : Int) - 300) :=
                                zpow_le_zpow_right₀ (by norm_num) (by omega)
                              have h2 : (2 : ℚ) ^ (128 : Int) ≤ (2 ^ 26 : ℚ) * (2 : ℚ) ^ (103 : Int) := by norm_num
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (103 : Int)]
                            rw [fp32RoundRneRat_hugeOverflow (zeroSign := false) hspLt h1]
                            have habsC : |fp32ToRat c| < (2 : ℚ) ^ (128 : Int) := by
                              rw [fp32ToRat_abs]
                              have h1' : (fp32Sig c : ℚ) < (2 : ℚ) ^ (24 : Int) := by exact_mod_cast hmcLt
                              have h2' : (2 : ℚ) ^ (fp32Exp c) ≤ (2 : ℚ) ^ (104 : Int) :=
                                zpow_le_zpow_right₀ (by norm_num) (fp32Exp_bounds hcFin).2
                              have h3' : (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ (104 : Int) = (2 : ℚ) ^ (128 : Int) := by norm_num
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (fp32Exp c)]
                            have hpBig : (2 : ℚ) ^ (130 : Int) ≤ (mpN : ℚ) * (2 : ℚ) ^ ep := by
                              have h1' : (2 : ℚ) ^ (23 : Int) ≤ (mpN : ℚ) := by exact_mod_cast hmpGe23
                              have h2' : (2 : ℚ) ^ (107 : Int) ≤ (2 : ℚ) ^ ep := zpow_le_zpow_right₀ (by norm_num) hepOvf
                              have h3' : (2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ (107 : Int) = (2 : ℚ) ^ (130 : Int) := by norm_num
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (107 : Int)]
                            have hsum_sign : (if fp32ToRat a * fp32ToRat b + fp32ToRat c < 0 then 1 else 0) = spN ∧
                                fp32ToRat a * fp32ToRat b + fp32ToRat c ≠ 0 ∧
                                fp32OvfThreshold ≤ |fp32ToRat a * fp32ToRat b + fp32ToRat c| := by
                              rw [hpRat]
                              have h2128 : (2 : ℚ) ^ (128 : Int) < (2 : ℚ) ^ (130 : Int) := by norm_num
                              have hovf2 : fp32OvfThreshold < (2 : ℚ) ^ (128 : Int) := by unfold fp32OvfThreshold; norm_num
                              rcases (by omega : spN = 0 ∨ spN = 1) with hs0 | hs1
                              · simp only [hs0, show ¬ (0 = 1) by omega, ↓reduceIte, one_mul]
                                have hlo : (2 : ℚ) ^ (128 : Int) < (mpN : ℚ) * (2 : ℚ) ^ ep + fp32ToRat c := by
                                  have := neg_abs_le (fp32ToRat c); linarith
                                have hpos : 0 < (mpN : ℚ) * (2 : ℚ) ^ ep + fp32ToRat c := by linarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (128 : Int)]
                                refine ⟨by simp [not_lt.mpr (le_of_lt hpos)], ne_of_gt hpos, ?_⟩
                                rw [abs_of_pos hpos]; linarith
                              · simp only [hs1, ↓reduceIte, neg_mul, one_mul]
                                have hhi : (mpN : ℚ) * (2 : ℚ) ^ ep - fp32ToRat c > (2 : ℚ) ^ (128 : Int) := by
                                  have := le_abs_self (fp32ToRat c); linarith
                                have hneg : -((mpN : ℚ) * (2 : ℚ) ^ ep) + fp32ToRat c < 0 := by linarith [zpow_pos (by norm_num : (0 : ℚ) < 2) (128 : Int)]
                                refine ⟨by simp [hneg], ne_of_lt hneg, ?_⟩
                                rw [abs_of_neg hneg]; linarith
                            unfold fp32RoundRneRat
                            rw [ite_false_of hsum_sign.2.1]; dsimp only
                            rw [hsum_sign.1, ite_true_of hsum_sign.2.2]
                          · rw [hpRat, hcRat]
                            have hcsLt := fp32Sign_lt c
                            have hsum_decomp : (if spN = 1 then (-1 : ℚ) else 1) * (mpN : ℚ) * (2 : ℚ) ^ ep +
                                (if fp32Sign c = 1 then (-1 : ℚ) else 1) * (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) =
                                (((if spN = 1 then (-1 : Int) else 1) * ((8 * mpN : Nat) : Int) : Int) : ℚ) * (2 : ℚ) ^ (ep - 3) +
                                ((if fp32Sign c = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300)) := by
                              have h8 : (2 : ℚ) ^ ep = (8 : ℚ) * (2 : ℚ) ^ (ep - 3) := by
                                rw [show ep = 3 + (ep - 3) by omega, zpow_add₀ (by norm_num)]; norm_num
                              rw [h8]; push_cast
                              rcases (by omega : spN = 0 ∨ spN = 1) with s1 | s1 <;>
                                rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;>
                                (simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                            rw [hsum_decomp]
                            have hδ0 : 0 < (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) :=
                              mul_pos (Nat.cast_pos.mpr hmcPos) (zpow_pos (by norm_num) _)
                            have hδ1 : (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) < (2 : ℚ) ^ (ep - 3) := by
                              have h1' : (fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300) < (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ ((ecOff : Int) - 300) :=
                                mul_lt_mul_of_pos_right (by exact_mod_cast hmcLt) (zpow_pos (by norm_num) _)
                              rw [← zpow_add₀ (by norm_num)] at h1'
                              have h2' : (2 : ℚ) ^ ((24 : Int) + ((ecOff : Int) - 300)) ≤ (2 : ℚ) ^ (ep - 3) :=
                                zpow_le_zpow_right₀ (by norm_num) (by omega)
                              linarith
                            have hres : (2 : ℚ) ^ ((ep - 3) + 25) ≤ |(((if spN = 1 then (-1 : Int) else 1) * ((8 * mpN : Nat) : Int) : Int) : ℚ) * (2 : ℚ) ^ (ep - 3) +
                                ((if fp32Sign c = 1 then (-1 : Int) else 1 : Int) : ℚ) * ((fp32Sig c : ℚ) * (2 : ℚ) ^ ((ecOff : Int) - 300))| := by
                              rw [← hsum_decomp, ← hpRat, ← hcRat]
                              have habsP : (2 : ℚ) ^ (23 : Int) * (2 : ℚ) ^ ep ≤ |fp32ToRat a * fp32ToRat b| := by
                                have hs1 : |if spN = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
                                rw [hpRat, abs_mul, abs_mul, hs1, one_mul, abs_of_pos (Nat.cast_pos.mpr hmpPos), abs_of_pos (zpow_pos (by norm_num) _)]
                                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmpGe23) (le_of_lt (zpow_pos (by norm_num) _))
                              have habsC : |fp32ToRat c| < (2 : ℚ) ^ (ep - 3) := by
                                rw [fp32ToRat_abs, ← hEcEq]; exact hδ1
                              have htri : |fp32ToRat a * fp32ToRat b| - |fp32ToRat c| ≤ |fp32ToRat a * fp32ToRat b + fp32ToRat c| := by
                                have := abs_sub_abs_le_abs_sub (fp32ToRat a * fp32ToRat b) (-(fp32ToRat c))
                                simpa [abs_neg] using this
                              have hpow22 : (2 : ℚ) ^ ((ep - 3) + 25) = (2 : ℚ) ^ (22 : Int) * (2 : ℚ) ^ ep := by
                                rw [← zpow_add₀ (by norm_num)]; congr 1; omega
                              have hpowm3 : (2 : ℚ) ^ (ep - 3) = (1 / 8 : ℚ) * (2 : ℚ) ^ ep := by
                                rw [show ep - 3 = (-3 : Int) + ep by omega, zpow_add₀ (by norm_num)]; norm_num
                              have hnum : (2 : ℚ) ^ (22 : Int) ≤ (2 : ℚ) ^ (23 : Int) - (1 / 8 : ℚ) := by norm_num
                              nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) ep]
                            have hcol := fp32RoundRneRat_stickyCollapse (zs := false)
                              (by rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;> simp [s2])
                              hδ0 hδ1 (by omega) (Or.inr hres)
                            rw [hcol]; congr 1
                            have heq4 : ((epOff - 4 : Nat) : Int) - 300 = (ep - 3) - 1 := by omega
                            rw [heq4, hnEff]
                            by_cases hsame : spN = fp32Sign c
                            · simp only [hsame, ↓reduceIte, aValN]
                              push_cast; rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2 <;>
                                (simp only [s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring)
                            · simp only [hsame, ↓reduceIte]
                              rw [Nat.cast_sub (by unfold aValN; omega : 1 ≤ aValN)]
                              simp only [aValN]
                              push_cast; rcases (by omega : spN = 0 ∨ spN = 1) with s1 | s1 <;>
                                rcases (by omega : fp32Sign c = 0 ∨ fp32Sign c = 1) with s2 | s2
                              · exact absurd (s1.trans s2.symm) hsame
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · simp only [s1, s2, show ¬ (0 = 1) by omega, ↓reduceIte]; ring
                              · exact absurd (s1.trans s2.symm) hsame
                        obtain ⟨_, mS, _, hMS, hPS, hBrCase⟩ := hBrCase.letValue_inv
                        obtain ⟨inpS, mScS, _, _, hScS, hSelS, hBrS⟩ := (SourceSemantics.evalExpr_matchValue_iff).mp hMS
                        obtain ⟨rfl, hmScS⟩ := evalTo_var (n := "same_s") rfl inpS mScS hScS; subst mScS
                        have hresS : out = fp32FmaRneSpec a b c ∧ mS = h := by
                          by_cases hsame : spN = fp32Sign c
                          · have hne0s : ¬ ((0 : F) = (sameSN : F)) := by simp [sameSN, hsame]
                            simp only [hne0s, ↓reduceIte, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                              pure, Except.pure, bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                            rcases hSelS with ⟨rfl, rfl⟩
                            obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                            obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                            obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                              (evalArgsTo_cons (evalTo_add (evalTo_var (n := "a_val") rfl) (evalTo_lit 1))
                              (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_lit 4))
                              (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                              (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                            subst mR'
                            have hadd1F : (aValN : F) + 1 = ((aValN + 1 : Nat) : F) := by push_cast; ring
                            simp only [instanceName_plain_some, hEpSub4, hadd1F] at hFR
                            obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hspLt (by unfold aValN; omega) (by unfold aValN; omega)
                              (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                            subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                            obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                            refine ⟨?_, hmS⟩
                            unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq (aValN + 1) (by simp [hsame])]
                            exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                          · simp only [sameSN, hsame, ↓reduceIte, Nat.cast_zero, SourceSemantics.selectArm, World.matchPattern,
                              matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure,
                              bind, Except.bind, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelS
                            rcases hSelS with ⟨rfl, rfl⟩
                            obtain ⟨_, mR, _, hCR, hMR, hBrS⟩ := hBrS.letValue_inv
                            obtain ⟨vsR, mR', hAR, hFR⟩ := hCR.call_inv
                            obtain ⟨rfl, hmR'⟩ := (evalArgsTo_cons (evalTo_var (n := "sp") rfl)
                              (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "a_val") rfl) (evalTo_lit 1))
                              (evalArgsTo_cons (evalTo_sub (evalTo_var (n := "ep_off") rfl) (evalTo_lit 4))
                              (evalArgsTo_cons (evalTo_var (n := "so") rfl) (evalArgsTo_cons (evalTo_var (n := "eo") rfl)
                              (evalArgsTo_cons (evalTo_var (n := "fo") rfl) evalArgsTo_nil)))))) vsR mR' hAR
                            subst mR'
                            have hsubF : (aValN : F) - 1 = ((aValN - 1 : Nat) : F) := by rw [Nat.cast_sub (by unfold aValN; omega)]; norm_num
                            simp only [instanceName_plain_some, hEpSub4, hsubF] at hFR
                            obtain ⟨hRnd, rfl, hmR⟩ := check_rne_1limb_eval_sound hspLt (by unfold aValN; omega) (by unfold aValN; omega)
                              (by omega) (by omega) (fp32Sign_lt out) (fp32ExpField_lt out) (fp32Frac_lt out) false hFR
                            subst mR; rw [matchPattern_wildcard] at hMR; cases hMR
                            obtain ⟨_, hmS⟩ := evalTo_lit 0 _ mS hBrS
                            refine ⟨?_, hmS⟩
                            unfold fp32FmaRneSpec; rw [hzsFalse, hStickyEq (aValN - 1) (by simp [hsame])]
                            exact (fp32_eq_pack rfl rfl rfl).trans hRnd.symm
                        obtain ⟨hEq, rfl⟩ := hresS
                        rw [matchPattern_wildcard] at hPS; cases hPS
                        obtain ⟨_, hmCase⟩ := evalTo_lit 0 _ mCase hBrCase
                        exact ⟨hEq, hmCase⟩
                      · have hne5 : ¬ ((5 : F) = caseF) := Ne.symm hc5
                        simp only [hne0, hne1, hne2, hne3, hne4, hne5, SourceSemantics.selectArm, World.matchPattern,
                          matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, pure, Except.pure, bind, Except.bind,
                          Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelCase
                        rcases hSelCase with ⟨rfl, rfl⟩
                        obtain ⟨h01, _⟩ := step_assertEq (evalTo_lit 0) (evalTo_lit 1) hBrCase
                        exact absurd h01 (by decide)
          obtain ⟨hEq, rfl⟩ := hresCase
          rw [matchPattern_wildcard] at hPCase; cases hPCase
          obtain ⟨_, hm2⟩ := evalTo_lit 0 _ m2 hBrC
          exact ⟨hEq, hm2⟩
      obtain ⟨hEq, rfl⟩ := hres2
      rw [matchPattern_wildcard] at hM2; cases hM2
      obtain ⟨_, hm1⟩ := evalTo_lit 0 _ m1 hBrP
      exact ⟨hEq, hm1⟩
  obtain ⟨houtEq, rfl⟩ := houtEq
  rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_lit 1 r h' body
  exact ⟨a, b, c, out, haFin, hbFin, hcFin, hoNonNaN, rfl, rfl, rfl, rfl, houtEq, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `Fp32Hinted::fp32_mul` (hinted `rounded_bits` output). -/
theorem fp32_mul_eval_sound {xa xb : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::fp32_mul" [.field xa, .field xb] h r h') :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧
      out = fp32MulRneSpec a b ∧ r = .field (out.toNat : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_fp32_mul (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.fp32_mul] at body
  obtain ⟨outV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, outC, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 7) (evalArgsTo_cons (evalTo_lit 0)
    (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_lit 0) evalArgsTo_nil)))))) _ m0 hKey
  subst m0
  have houtF : ∃ xout : F, (outC.toValue : SourceValue F) = .field xout := by
    simp only [Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore,
      Generic.hasType, Bool.and_eq_true, decide_eq_true_eq] at hTyp
    cases outC with
    | field x => exact ⟨x, by simp [Constant.toValue, Value.mapAddress]⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at hTyp
  obtain ⟨xout, hxout⟩ := houtF
  rw [hxout, matchPattern_bind] at hM0; cases hM0
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_var (n := "out") rfl) evalArgsTo_nil))) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨a, b, out, haF, hbF, hoN, rfl, rfl, rfl, houtEq, rfl, hm1⟩ := verify_fp32_mul_eval_sound hF1
  subst m1; rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_var (n := "out") rfl r h' body
  exact ⟨a, b, out, haF, hbF, hoN, rfl, rfl, houtEq, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `Fp32Hinted::fp32_add` (hinted `rounded_bits` output). -/
theorem fp32_add_eval_sound {xa xb : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::fp32_add" [.field xa, .field xb] h r h') :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧
      out = fp32AddRneSpec a b ∧ r = .field (out.toNat : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_fp32_add (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.fp32_add] at body
  obtain ⟨outV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, outC, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 7) (evalArgsTo_cons (evalTo_lit 1)
    (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_lit 0) evalArgsTo_nil)))))) _ m0 hKey
  subst m0
  have houtF : ∃ xout : F, (outC.toValue : SourceValue F) = .field xout := by
    simp only [Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore,
      Generic.hasType, Bool.and_eq_true, decide_eq_true_eq] at hTyp
    cases outC with
    | field x => exact ⟨x, by simp [Constant.toValue, Value.mapAddress]⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at hTyp
  obtain ⟨xout, hxout⟩ := houtF
  rw [hxout, matchPattern_bind] at hM0; cases hM0
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_var (n := "out") rfl) evalArgsTo_nil))) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨a, b, out, haF, hbF, hoN, rfl, rfl, rfl, houtEq, rfl, hm1⟩ := verify_fp32_add_eval_sound hF1
  subst m1; rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_var (n := "out") rfl r h' body
  exact ⟨a, b, out, haF, hbF, hoN, rfl, rfl, houtEq, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `Fp32Hinted::fp32_fma` (hinted `rounded_bits` output). -/
theorem fp32_fma_eval_sound {xa xb xc : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fp32Hinted::fp32_fma" [.field xa, .field xb, .field xc] h r h') :
    ∃ a b c out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧
      out = fp32FmaRneSpec a b c ∧ r = .field (out.toNat : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_fp32_fma (by decide +kernel) ev
  dsimp only [Emitted.Fp32Hinted.fp32_fma] at body
  obtain ⟨outV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, outC, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨_, hm0⟩ := (evalTo_tuple (evalArgsTo_cons (evalTo_lit 7) (evalArgsTo_cons (evalTo_lit 2)
    (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_var (n := "c") rfl) evalArgsTo_nil)))))) _ m0 hKey
  subst m0
  have houtF : ∃ xout : F, (outC.toValue : SourceValue F) = .field xout := by
    simp only [Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore,
      Generic.hasType, Bool.and_eq_true, decide_eq_true_eq] at hTyp
    cases outC with
    | field x => exact ⟨x, by simp [Constant.toValue, Value.mapAddress]⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at hTyp
  obtain ⟨xout, hxout⟩ := houtF
  rw [hxout, matchPattern_bind] at hM0; cases hM0
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨rfl, hm1'⟩ := (evalArgsTo_cons (evalTo_var (n := "a") rfl) (evalArgsTo_cons (evalTo_var (n := "b") rfl)
    (evalArgsTo_cons (evalTo_var (n := "c") rfl) (evalArgsTo_cons (evalTo_var (n := "out") rfl) evalArgsTo_nil)))) vs1 m1' hA1
  subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨a, b, c, out, haF, hbF, hcF, hoN, rfl, rfl, rfl, rfl, houtEq, rfl, hm1⟩ := verify_fp32_fma_eval_sound hF1
  subst m1; rw [matchPattern_wildcard] at hM1; cases hM1
  obtain ⟨rfl, rfl⟩ := evalTo_var (n := "out") rfl r h' body
  exact ⟨a, b, c, out, haF, hbF, hcF, hoN, rfl, rfl, rfl, houtEq, rfl, rfl⟩

/-! ## Section 7: Headline AIR Soundness Theorems (`fp32HintedRne_sound`) -/

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32Hinted::fp32_mul`. -/
theorem fp32MulAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32Hinted::fp32_mul", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32MulRneSpec a b := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, out, ha, hb, ho, rfl, rfl, hout, hEq, _⟩ := fp32_mul_eval_sound hev
  exact ⟨a, b, out, ha, hb, ho, rfl, rfl, Value.field.inj hEq, hout⟩

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32Hinted::fp32_add`. -/
theorem fp32AddAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32Hinted::fp32_add", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32AddRneSpec a b := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, out, ha, hb, ho, rfl, rfl, hout, hEq, _⟩ := fp32_add_eval_sound hev
  exact ⟨a, b, out, ha, hb, ho, rfl, rfl, Value.field.inj hEq, hout⟩

/-- Exact IEEE-754 binary32 RNE AIR soundness for `Fp32Hinted::fp32_fma`. -/
theorem fp32FmaAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {xa xb xc outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"Fp32Hinted::fp32_fma", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb, .field xc]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ a b c out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
      xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧ outF = (out.toNat : F) ∧
      out = fp32FmaRneSpec a b c := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨a, b, c, out, ha, hb, hc, ho, rfl, rfl, rfl, hout, hEq, _⟩ := fp32_fma_eval_sound hev
  exact ⟨a, b, c, out, ha, hb, hc, ho, rfl, rfl, rfl, Value.field.inj hEq, hout⟩

/-- **Combined Headline Theorem (`fp32HintedRne_sound`)**: For any compiled Formal Aiur
`Fp32Hinted` artifact (`"fp.round"`), accepting AIR traces for `fp32_mul`, `fp32_add`, and
`fp32_fma` enforce exact IEEE-754-2019 binary32 RNE semantics on all finite non-NaN inputs
(zero dishonest hint acceptance, exact tie-to-even, exact sticky bits, exact subnormals/overflow)! -/
theorem fp32HintedRne_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    (∀ {rom xa xb outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32Hinted::fp32_mul", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32MulRneSpec a b) ∧
    (∀ {rom xa xb outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32Hinted::fp32_add", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32AddRneSpec a b) ∧
    (∀ {rom xa xb xc outF wires output rows},
      compiled.artifact.check rom ⟨"Fp32Hinted::fp32_fma", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field xa, .field xb, .field xc]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ a b c out : UInt32, isFinite32 a ∧ isFinite32 b ∧ isFinite32 c ∧ isNonNaN32 out ∧
        xa = (a.toNat : F) ∧ xb = (b.toNat : F) ∧ xc = (c.toNat : F) ∧ outF = (out.toNat : F) ∧
        out = fp32FmaRneSpec a b c) :=
  ⟨fun h1 h2 h3 => fp32MulAir_sound compiled h1 h2 h3,
   fun h1 h2 h3 => fp32AddAir_sound compiled h1 h2 h3,
   fun h1 h2 h3 => fp32FmaAir_sound compiled h1 h2 h3⟩

/-! ## Section 8: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Float.Fp32Hinted.fp32HintedRne_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp32HintedRne_sound

end IxCCAiurZkml.Float.Fp32Hinted
