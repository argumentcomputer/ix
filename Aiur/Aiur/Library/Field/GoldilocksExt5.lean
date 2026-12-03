import Aiur.Library.Field
import Aiur.Library.Frontend

/-! # Goldilocks Quintic Binomial Extension (`Fp[X] / (X^5 - 3)`) for Protocol `v7`

In-circuit arithmetic for `ExtGoldilocks5 = [Field; 5]` (order `p^5 ≈ 2^320`):
- `eg5_mul`: 14-multiplication split-Karatsuba (`2 + 3` split reusing `a4 * b4`)
  modulo `X^5 - 3`.
- `eg5_inv_nonzero`: hinted inverse checked via `eg5_mul(a, inv) == [1, 0, 0, 0, 0]`
  in 14 base-field multiplications (eliminating a 5×5 adjugate).
-/
namespace Aiur.Library.Field.GoldilocksExt5
open Aiur

def dependencies : Modules.Program Nat := Library.Field.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module GoldilocksExt5 {
  type Ext5 = [Field; 5];

  inline fn eg5_zero() -> Ext5 { [0, 0, 0, 0, 0] }
  inline fn eg5_one() -> Ext5 { [1, 0, 0, 0, 0] }
  inline fn eg5_embed(x: Field) -> Ext5 { [x, 0, 0, 0, 0] }

  inline fn eg5_add(a: Ext5, b: Ext5) -> Ext5 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
  }

  inline fn eg5_sub(a: Ext5, b: Ext5) -> Ext5 {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3], a[4] - b[4]]
  }

  inline fn eg5_neg(a: Ext5) -> Ext5 {
    [0 - a[0], 0 - a[1], 0 - a[2], 0 - a[3], 0 - a[4]]
  }

  inline fn eg5_scale(s: Field, a: Ext5) -> Ext5 {
    [s * a[0], s * a[1], s * a[2], s * a[3], s * a[4]]
  }

  inline fn eg5_is_zero(a: Ext5) -> Field {
    Fields::is_zero(a[0]) * Fields::is_zero(a[1]) * Fields::is_zero(a[2])
      * Fields::is_zero(a[3]) * Fields::is_zero(a[4])
  }

  inline fn eg5_eq(a: Ext5, b: Ext5) -> Field {
    eg5_is_zero(eg5_sub(a, b))
  }

  -- 14-multiplication split-Karatsuba product modulo `X^5 - 3`:
  -- Decomposes A = A_lo + X^2 * A_hi, B = B_lo + X^2 * B_hi (2-term × 3-term split).
  inline fn eg5_mul(a: Ext5, b: Ext5) -> Ext5 {
    -- A_lo * B_lo (3 muls)
    let p0 = a[0] * b[0];
    let p1 = a[1] * b[1];
    let p01 = (a[0] + a[1]) * (b[0] + b[1]) - p0 - p1;
    -- A_hi * B_hi (6 muls)
    let q0 = a[2] * b[2];
    let q1 = a[3] * b[3];
    let q2 = a[4] * b[4];
    let q01 = (a[2] + a[3]) * (b[2] + b[3]) - q0 - q1;
    let q02 = (a[2] + a[4]) * (b[2] + b[4]) - q0 - q2;
    let q12 = (a[3] + a[4]) * (b[3] + b[4]) - q1 - q2;
    -- (A_lo + A_hi) * (B_lo + B_hi) (5 new muls; reuses q2 = a[4] * b[4])
    let s0 = a[0] + a[2];
    let s1 = a[1] + a[3];
    let s2 = a[4];
    let t0 = b[0] + b[2];
    let t1 = b[1] + b[3];
    let t2 = b[4];
    let r0 = s0 * t0;
    let r1 = s1 * t1;
    let r01 = (s0 + s1) * (t0 + t1) - r0 - r1;
    let r02 = (s0 + s2) * (t0 + t2) - r0 - q2;
    let r12 = (s1 + s2) * (t1 + t2) - r1 - q2;
    -- Cross terms M = (A_lo + A_hi)(B_lo + B_hi) - A_lo*B_lo - A_hi*B_hi
    let m0 = r0 - p0 - q0;
    let m1 = r01 - p01 - q01;
    let m2 = (r02 + r1) - p1 - (q02 + q1);
    let m3 = r12 - q12;
    -- Unreduced degree-8 coefficients c0..c8, then fold X^(5+k) = 3 * X^k
    let c0 = p0;
    let c1 = p01;
    let c2 = p1 + m0;
    let c3 = m1;
    let c4 = m2 + q0;
    let c5 = m3 + q01;
    let c6 = q02 + q1;
    let c7 = q12;
    let c8 = q2;
    [c0 + 3 * c5, c1 + 3 * c6, c2 + 3 * c7, c3 + 3 * c8, c4]
  }

  -- Hinted nonzero inverse in 14 base Goldilocks multiplications:
  -- checks `eg5_mul(a, inv) == [1, 0, 0, 0, 0]`.
  inline fn eg5_inv_nonzero(a: Ext5) -> Ext5 {
    let inv = hint::<[Field; 5]>("goldilocks.ext5_inverse", (a[0], a[1], a[2], a[3], a[4]));
    let prod = eg5_mul(a, inv);
    assert_eq!(prod[0], 1);
    assert_eq!(prod[1], 0);
    assert_eq!(prod[2], 0);
    assert_eq!(prod[3], 0);
    assert_eq!(prod[4], 0);
    inv
  }
}
⟧

end Aiur.Library.Field.GoldilocksExt5
