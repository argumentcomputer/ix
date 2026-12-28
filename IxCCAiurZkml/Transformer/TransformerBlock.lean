import IxCCAiurZkml.Common
import IxCCAiurZkml.Matmul.Blake2bPacked
import IxCCAiurZkml.Matmul.Freivalds
import IxCCAiurZkml.Transformer.TransformerSpec

/-! # End-to-End Certified Formal Aiur Transformer Block (`IxCCAiurZkml.Transformer.TransformerBlock`)

Single end-to-end Formal Aiur circuit wiring EVERY component of a causal Pre-Norm SwiGLU / GeLU
Transformer block with zero `Fp32Hinted` and zero unverified gaps:
1. **Input Binding + Pre-Attn Zero-LUT Algebraic RMSNorm:** streams `X` (`T × D`) ONCE, checks
   `INT8` bounds via `ZkmlLuts::int8_to_u8`, hashes into `== root_x`, verifies unique integer
   `rsqrt` `y` via `y^2 * v ≤ 1024^2 * D < (y+1)^2 * v`, stores `X` and `X_norm` in ROM + hashes
   `X_norm` into `root_xnorm`.
2. **Batched Q/K/V Right-Freivalds + `TensorBlobV1` (`0xE9 14` `B2M16`) Weight Binding:** verifies
   exact multi-chunk `TensorBlobV1` roots `(rwq, rwk, rwv)` on `W_Q, W_K, W_V`, streams `X_norm`
   from ROM **ONCE** (`3×` cheaper), checks `X_norm(v_Q + γ v_K + γ^2 v_V) = (Q + γ K + γ^2 V) r_rev(α)`,
   range-checks `Q_i32, K_i32, V_i32`, and quantizes to `Q_8, K_8, V_8` in ROM.
3. **Causal Multi-Head Attention + Shift-Invariant 2-Byte `512`-Row LUT Softmax:** computes exact
   causal dot products `Q[i]·K[j]` (`j ≤ i`), enforces exact `max` (`d_j = m - u_j ≥ 0` +
   `∑ is_zero(d_j) ≠ 0`), evaluates `exp_hi(d_hi) * exp_lo(d_lo) / 65536`, enforces exact
   floor normalization `p_j = ⌊256 * e_j / Z⌋` (`p_j * Z + rem_j == 256 * e_j`, `0 ≤ rem_j < Z`),
   and computes exact weighted value sum `Attn` in ROM + `root_attn`.
4. **O-Projection Certified Freivalds + Residual 1 + Pre-FFN Algebraic RMSNorm:** binds `W_O`
   to `TensorBlobV1` root `rwo`, checks `Attn * W_O == O_i32`, computes overflow-proof Residual 1
   `H1 = ⌊(X + O_8)/2⌋`, and runs algebraic RMSNorm 2 → `H1_norm` + `root_h1norm`.
5. **Batched Gate/Up Right-Freivalds + `256`-Row Exact `SiLU` (SwiGLU) / `GeLU` LUT:** binds
   `W_gate, W_up` to `TensorBlobV1` roots `(rwg, rwu)`, streams `H1_norm` from ROM **ONCE** (`2×`
   cheaper), checks `H1_norm(v_gate + γ v_up) = (Gate + γ Up) r_rev(α)`, applies `SiLU` (`act_mode = 0`)
   or `GeLU` (`act_mode = 1`) LUT → `FFN_mid` + `root_ffn`.
6. **Down-Projection Certified Freivalds + Residual 2 + Output & Weight-Manifest Binding:**
   binds `W_down` to `TensorBlobV1` root `rwd`, checks `FFN_mid * W_down == Down_i32`, computes
   Residual 2 `Y = ⌊(H1 + Down_8)/2⌋`, constrains `hash(Y) == root_out`, and constrains
   7-way `B2M16` weight manifest `hash_manifest7(rwq..rwd) == root_weights`.

Also exposes standalone entrypoints `verify_rmsnorm_row`, `verify_softmax_row`, and
`eval_silu_pwq` (`256`-row piecewise-quadratic LUT) for targeted unit & negative-control testing.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Transformer.Block

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml
open IxCCAiurZkml.Matmul.Blake2bPacked
open IxCCAiurZkml.Matmul.Freivalds
open IxCCAiurZkml.Transformer

/-! ## Section 1: Compact Non-Linearity LUT Module (`TransformerLuts` — 1,280 Rows Total) -/

def transformerLutDecls : Modules.Program Nat := aiur_library% ⟦
module TransformerLuts {
  table exp_hi_in: (Field,) {}
  table exp_hi_out: Field {}
  map exp_hi(k: Field) -> Field = exp_hi_in => exp_hi_out;

  table exp_lo_in: (Field,) {}
  table exp_lo_out: Field {}
  map exp_lo(k: Field) -> Field = exp_lo_in => exp_lo_out;

  table act_i8_in: (Field,) {}
  table silu_i8_out: Field {}
  map silu_i8(x: Field) -> Field = act_i8_in => silu_i8_out;

  table gelu_i8_out: Field {}
  map gelu_i8(x: Field) -> Field = act_i8_in => gelu_i8_out;

  table silu_pwq_out: (Field, Field, Field) {}
  map silu_pwq(hi: Field) -> (Field, Field, Field) = act_i8_in => silu_pwq_out;
}
⟧

def transformerLutTables : List (Generic.Table Nat) := [
  ⟨"exp_hi_in",    .tuple [.field], (List.range 256).map fun k => .tuple [.literal k]⟩,
  ⟨"exp_hi_out",   .field,          expHiTable.map fun v => .literal v⟩,
  ⟨"exp_lo_in",    .tuple [.field], (List.range 256).map fun k => .tuple [.literal k]⟩,
  ⟨"exp_lo_out",   .field,          expLoTable.map fun v => .literal v⟩,
  ⟨"act_i8_in",    .tuple [.field], int8SignedOrder.map fun z => .tuple [.literal (signedToGoldilocksNat z)]⟩,
  ⟨"silu_i8_out",  .field,          siluI8Table.map fun z => .literal (signedToGoldilocksNat z)⟩,
  ⟨"gelu_i8_out",  .field,          geluI8Table.map fun z => .literal (signedToGoldilocksNat z)⟩,
  ⟨"silu_pwq_out", .tuple [.field, .field, .field],
    siluPwqTable.map fun (c0, c1, c2) =>
      .tuple [.literal (signedToGoldilocksNat c0),
              .literal (signedToGoldilocksNat c1),
              .literal (signedToGoldilocksNat c2)]⟩
]

def transformerLutsNat : Modules.Program Nat :=
  { transformerLutDecls with modules := transformerLutDecls.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := transformerLutTables }
        | body => body } }

/-! ## Section 2: End-to-End Formal Aiur Module `TransformerBlock` -/

def blockDeps : Modules.Program Nat :=
  Aiur.Library.U8.templates.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Matmul.Blake2bPacked.declarations
    |>.append zkmlLutsNat
    |>.append transformerLutsNat
    |>.append freivaldsCommittedDecls

def declarations : Modules.Program Nat := aiur_library% blockDeps ⟦
module TransformerBlock {
  type WordP   = [Field; 2];
  type DigestP = [WordP; 8];
  type Block128P = [WordP; 16];
  type Buf14   = [WordP; 14];
  type Vec5    = [Field; 5];
  type Vec8    = [Field; 8];

  enum Row8       { Nil, Cons(Vec8, &Row8) }
  enum MatRows    { Nil, Cons(&Row8, &MatRows) }
  enum FList      { Nil, Cons(Field, &FList) }
  enum YChunk8    { Nil, Cons([Vec5; 8], &YChunk8) }
  enum ZList      { Nil, Cons(Vec5, &ZList) }
  enum DigestList { Nil, Cons(DigestP, &DigestList) }

  inline fn wp0() -> WordP { [0, 0] }
  inline fn vec5_zero() -> Vec5 { [0, 0, 0, 0, 0] }
  inline fn vec8_zero() -> Vec8 { [0, 0, 0, 0, 0, 0, 0, 0] }
  inline fn digest_zero() -> DigestP { [wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0()] }
  inline fn buf14_zero() -> Buf14 {
    [wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0(),
     wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0()]
  }

  inline fn vec5_add(a: Vec5, b: Vec5) -> Vec5 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
  }

  inline fn vec5_scale(s: Field, v: Vec5) -> Vec5 {
    [s * v[0], s * v[1], s * v[2], s * v[3], s * v[4]]
  }

  inline fn vec5_constrain_eq(a: Vec5, b: Vec5) -> () {
    constrain_eq!(a[0], b[0], "tb freivalds z!=w [0]");
    constrain_eq!(a[1], b[1], "tb freivalds z!=w [1]");
    constrain_eq!(a[2], b[2], "tb freivalds z!=w [2]");
    constrain_eq!(a[3], b[3], "tb freivalds z!=w [3]");
    constrain_eq!(a[4], b[4], "tb freivalds z!=w [4]");
  }

  inline fn pack4f(b0: Field, b1: Field, b2: Field, b3: Field) -> Field {
    b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  }

  inline fn int8_pack8(x: Vec8) -> WordP {
    let u0 = ZkmlLuts::int8_to_u8(x[0]); let u1 = ZkmlLuts::int8_to_u8(x[1]);
    let u2 = ZkmlLuts::int8_to_u8(x[2]); let u3 = ZkmlLuts::int8_to_u8(x[3]);
    let u4 = ZkmlLuts::int8_to_u8(x[4]); let u5 = ZkmlLuts::int8_to_u8(x[5]);
    let u6 = ZkmlLuts::int8_to_u8(x[6]); let u7 = ZkmlLuts::int8_to_u8(x[7]);
    [pack4f(u0, u1, u2, u3), pack4f(u4, u5, u6, u7)]
  }

  inline fn check_u32(x: Field) -> () {
    let _ = Blake2bPacked::u32_to_bytes(x);
  }

  -- Checked `0 <= x < 65536` via built-in `"u32.bytes"` with upper bytes constrained 0.
  inline fn check_u16(x: Field) -> (Field, Field) {
    let bs = Blake2bPacked::u32_to_bytes(x);
    constrain_eq!(UInt8::to_field(bs[2]), 0, "tb u16 hi byte 2");
    constrain_eq!(UInt8::to_field(bs[3]), 0, "tb u16 hi byte 3");
    (UInt8::to_field(bs[0]), UInt8::to_field(bs[1]))
  }

  -- Checked `0 <= x < 2^48` via built-in `"bytes_le"` (for algebraic RMSNorm inequalities).
  fn check_u48(x: Field) -> () {
    let raw = hint::<[Field; 8]>("bytes_le", x);
    let (b0, b1) = UInt8::from_fields(raw[0], raw[1]);
    let (b2, b3) = UInt8::from_fields(raw[2], raw[3]);
    let (b4, b5) = UInt8::from_fields(raw[4], raw[5]);
    let lo = Blake2bPacked::pack4(b0, b1, b2, b3);
    let hi = UInt8::to_field(b4) + 256 * UInt8::to_field(b5);
    constrain_eq!(lo + 4294967296 * hi, x, "tb u48 recomposition");
  }

  -- Read a range-checked `DigestP` (`16` fields = `2 × read8`) from advice channel `3`.
  fn read_digest_ch3(off: Field) -> DigestP {
    let a = hint::<[Field; 8]>("stark.io.read8", (3, off));
    let b = hint::<[Field; 8]>("stark.io.read8", (3, off + 8));
    check_u32(a[0]); check_u32(a[1]); check_u32(a[2]); check_u32(a[3]);
    check_u32(a[4]); check_u32(a[5]); check_u32(a[6]); check_u32(a[7]);
    check_u32(b[0]); check_u32(b[1]); check_u32(b[2]); check_u32(b[3]);
    check_u32(b[4]); check_u32(b[5]); check_u32(b[6]); check_u32(b[7]);
    [[a[0], a[1]], [a[2], a[3]], [a[4], a[5]], [a[6], a[7]],
     [b[0], b[1]], [b[2], b[3]], [b[4], b[5]], [b[6], b[7]]]
  }

  -- 7-way `B2M16` node tree folding the 7 `TensorBlobV1` weight roots into one manifest digest.
  fn hash_weight_manifest7(
    rwq: DigestP, rwk: DigestP, rwv: DigestP, rwo: DigestP,
    rwg: DigestP, rwu: DigestP, rwd: DigestP
  ) -> DigestP {
    let n01   = Blake2bPacked::b2m_node_compress_packed(rwq, rwk, 0);
    let n23   = Blake2bPacked::b2m_node_compress_packed(rwv, rwo, 0);
    let n45   = Blake2bPacked::b2m_node_compress_packed(rwg, rwu, 0);
    let n0123 = Blake2bPacked::b2m_node_compress_packed(n01, n23, 0);
    let n456  = Blake2bPacked::b2m_node_compress_packed(n45, rwd, 0);
    Blake2bPacked::b2m_node_compress_packed(n0123, n456, 1)
  }

  -- ── List Reversal Helpers ──

  fn rev_row8(xs: &Row8, acc: &Row8) -> &Row8 {
    match *xs {
      Row8::Nil => acc,
      Row8::Cons(v, rest) => rev_row8(rest, &Row8::Cons(v, acc)),
    }
  }

  fn rev_mat(xs: &MatRows, acc: &MatRows) -> &MatRows {
    match *xs {
      MatRows::Nil => acc,
      MatRows::Cons(r, rest) => rev_mat(rest, &MatRows::Cons(r, acc)),
    }
  }

  fn rev_flist(xs: &FList, acc: &FList) -> &FList {
    match *xs {
      FList::Nil => acc,
      FList::Cons(v, rest) => rev_flist(rest, &FList::Cons(v, acc)),
    }
  }

  fn rev_ychunk8(xs: &YChunk8, acc: &YChunk8) -> &YChunk8 {
    match *xs {
      YChunk8::Nil => acc,
      YChunk8::Cons(c, rest) => rev_ychunk8(rest, &YChunk8::Cons(c, acc)),
    }
  }

  fn rev_zlist(xs: &ZList, acc: &ZList) -> &ZList {
    match *xs {
      ZList::Nil => acc,
      ZList::Cons(v, rest) => rev_zlist(rest, &ZList::Cons(v, acc)),
    }
  }

  fn skip_row8(r: &Row8, n: Field) -> &Row8 {
    match n {
      0 => r,
      _ => match *r {
        Row8::Nil => { constrain_eq!(0, 1, "skip_row8 underflow"); &Row8::Nil },
        Row8::Cons(_, rest) => skip_row8(rest, n - 1),
      },
    }
  }

  -- ── Exact Checked Quantization & Non-Linearity Primitives ──

  -- Checked `floor(val / 256)` for `|val| <= 2^19` producing signed `INT8`.
  fn quant_div256_i8(val: Field) -> Field {
    let u = val + 1048576;
    let (qu, rem) = hint::<(Field, Field)>("ixcc.divmod", (u, 256));
    let _ = UInt8::from_field(rem);
    let q = qu - 4096;
    let _ = ZkmlLuts::int8_to_u8(q);
    constrain_eq!(256 * qu + rem, u, "tb quant_div256_i8");
    q
  }

  -- Checked `floor(c_i32 / q_shift)` producing signed `INT8` (also enforces `c_i32` bounds!).
  fn quant_div_shift_i8(c: Field, q_shift: Field) -> Field {
    let u = c + 128 * q_shift;
    let (qu, rem) = hint::<(Field, Field)>("ixcc.divmod", (u, q_shift));
    let q = qu - 128;
    let _ = ZkmlLuts::int8_to_u8(q);
    check_u32(rem);
    check_u32(q_shift - 1 - rem);
    constrain_eq!(qu * q_shift + rem, u, "tb quant_div_shift_i8");
    q
  }

  -- Checked `floor((a + b) / 2)` for `a, b ∈ [-128, 127]` (overflow-proof Residual!).
  inline fn residual_half_i8(a: Field, b: Field) -> Field {
    let u = a + b + 256;
    let (qu, rem) = hint::<(Field, Field)>("ixcc.divmod", (u, 2));
    constrain_eq!(rem * (rem - 1), 0, "tb residual rem bit");
    let r = qu - 128;
    let _ = ZkmlLuts::int8_to_u8(r);
    constrain_eq!(2 * qu + rem, u, "tb residual div2");
    r
  }

  -- Checked SwiGLU (`act_mode = 0`) / GeLU-gated (`act_mode = 1`) elementwise product `floor(act(g)*u / 128)`.
  fn ffn_gate_up_elem(act_mode: Field, g: Field, up: Field) -> Field {
    let ag = match act_mode {
      0 => TransformerLuts::silu_i8(g),
      _ => TransformerLuts::gelu_i8(g),
    };
    let u = ag * up + 16384;
    let (qu, rem) = hint::<(Field, Field)>("ixcc.divmod", (u, 128));
    let _ = UInt8::from_fields(rem, rem + 128);
    let out = qu - 128;
    let _ = ZkmlLuts::int8_to_u8(out);
    constrain_eq!(128 * qu + rem, u, "tb ffn_gate_up div128");
    out
  }

  -- High-resolution `256`-row piecewise-quadratic `SiLU` evaluator (`x = 16 * hi + lo`, `lo ∈ [0, 15]`).
  -- Returns `(C0 + C1 * lo + C2 * lo^2)` (exact `256 * Q8.16`, degree-2 polynomial in `lo`!).
  fn eval_silu_pwq(hi: Field, lo: Field) -> Field {
    let _ = UInt8::from_fields(lo, lo + 240); -- proves `0 <= lo <= 15`!
    let (c0, c1, c2) = TransformerLuts::silu_pwq(hi);
    let lo2 = lo * lo;
    c0 + c1 * lo + c2 * lo2
  }

  -- ── Component 1: Zero-LUT Algebraic RMSNorm (`y^2 * v <= 1048576 * D < (y + 1)^2 * v`) ──

  inline fn sum_sq8(v: Vec8) -> Field {
    v[0]*v[0] + v[1]*v[1] + v[2]*v[2] + v[3]*v[3]
      + v[4]*v[4] + v[5]*v[5] + v[6]*v[6] + v[7]*v[7]
  }

  fn row_energy(r: &Row8, acc: Field) -> Field {
    match *r {
      Row8::Nil => acc,
      Row8::Cons(v, rest) => row_energy(rest, acc + sum_sq8(v)),
    }
  }

  -- Verify algebraic `rsqrt` hint `y` against exact integer variance `v >= D`.
  fn check_rmsnorm_rsqrt(d: Field, v: Field, y: Field) -> () {
    let _ = check_u16(y);
    let num = 1048576 * d;
    let y2v = (y * y) * v;
    let y1 = y + 1;
    let y1v = (y1 * y1) * v;
    check_u48(num - y2v);
    check_u48(y1v - 1 - num);
  }

  -- Apply `x_norm[j] = floor(x[j] * y / 256)` to a `Row8` (in pairs of 16 elems) while hashing `X_norm`!
  fn rmsnorm_apply_row(
    r: &Row8, y: Field, out_rev: &Row8,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_bytes: Field
  ) -> (&Row8, DigestP, Buf14, Field, Field) {
    match *r {
      Row8::Nil => (rev_row8(out_rev, &Row8::Nil), h, buf, fill, t_lo),
      Row8::Cons(v0, rest0) => match *rest0 {
        Row8::Nil => { constrain_eq!(0, 1, "rmsnorm_apply_row expects even Row8"); (&Row8::Nil, h, buf, fill, t_lo) },
        Row8::Cons(v1, rest1) => {
          let n0: Vec8 = [
            quant_div256_i8(v0[0] * y), quant_div256_i8(v0[1] * y),
            quant_div256_i8(v0[2] * y), quant_div256_i8(v0[3] * y),
            quant_div256_i8(v0[4] * y), quant_div256_i8(v0[5] * y),
            quant_div256_i8(v0[6] * y), quant_div256_i8(v0[7] * y)
          ];
          let n1: Vec8 = [
            quant_div256_i8(v1[0] * y), quant_div256_i8(v1[1] * y),
            quant_div256_i8(v1[2] * y), quant_div256_i8(v1[3] * y),
            quant_div256_i8(v1[4] * y), quant_div256_i8(v1[5] * y),
            quant_div256_i8(v1[6] * y), quant_div256_i8(v1[7] * y)
          ];
          let w0 = int8_pack8(n0);
          let w1 = int8_pack8(n1);
          let (h1, b1, f1, t1) = FreivaldsCommitted::raw_push2(h, buf, fill, t_lo, total_bytes, w0, w1);
          let out1 = &Row8::Cons(n1, &Row8::Cons(n0, out_rev));
          rmsnorm_apply_row(rest1, y, out1, h1, b1, f1, t1, total_bytes)
        },
      },
    }
  }

  -- Standalone unit/negative-control entrypoint for one algebraic RMSNorm row (16 elements).
  fn verify_rmsnorm_row16(x0: Vec8, x1: Vec8, y: Field, exp0: Vec8, exp1: Vec8) -> Field {
    let _ = int8_pack8(x0);
    let _ = int8_pack8(x1);
    let v = 16 + sum_sq8(x0) + sum_sq8(x1);
    check_rmsnorm_rsqrt(16, v, y);
    constrain_eq!(quant_div256_i8(x0[0] * y), exp0[0], "rms16[0]");
    constrain_eq!(quant_div256_i8(x0[1] * y), exp0[1], "rms16[1]");
    constrain_eq!(quant_div256_i8(x0[2] * y), exp0[2], "rms16[2]");
    constrain_eq!(quant_div256_i8(x0[3] * y), exp0[3], "rms16[3]");
    constrain_eq!(quant_div256_i8(x0[4] * y), exp0[4], "rms16[4]");
    constrain_eq!(quant_div256_i8(x0[5] * y), exp0[5], "rms16[5]");
    constrain_eq!(quant_div256_i8(x0[6] * y), exp0[6], "rms16[6]");
    constrain_eq!(quant_div256_i8(x0[7] * y), exp0[7], "rms16[7]");
    constrain_eq!(quant_div256_i8(x1[0] * y), exp1[0], "rms16[8]");
    constrain_eq!(quant_div256_i8(x1[1] * y), exp1[1], "rms16[9]");
    constrain_eq!(quant_div256_i8(x1[2] * y), exp1[2], "rms16[10]");
    constrain_eq!(quant_div256_i8(x1[3] * y), exp1[3], "rms16[11]");
    constrain_eq!(quant_div256_i8(x1[4] * y), exp1[4], "rms16[12]");
    constrain_eq!(quant_div256_i8(x1[5] * y), exp1[5], "rms16[13]");
    constrain_eq!(quant_div256_i8(x1[6] * y), exp1[6], "rms16[14]");
    constrain_eq!(quant_div256_i8(x1[7] * y), exp1[7], "rms16[15]");
    1
  }

  -- Load `X` (`T × D`) ONCE from channel `0`, hash against `root_x`, store in ROM, and run RMSNorm 1!
  fn load_x_row(
    off: Field, dt_rem: Field, row_rev: &Row8,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_x: Field
  ) -> (Field, &Row8, DigestP, Buf14, Field, Field) {
    match dt_rem {
      0 => (off, rev_row8(row_rev, &Row8::Nil), h, buf, fill, t_lo),
      _ => {
        let v0 = hint::<Vec8>("stark.io.read8", (0, off));
        let v1 = hint::<Vec8>("stark.io.read8", (0, off + 8));
        let w0 = int8_pack8(v0);
        let w1 = int8_pack8(v1);
        let (h1, b1, f1, t1) = FreivaldsCommitted::raw_push2(h, buf, fill, t_lo, total_x, w0, w1);
        load_x_row(off + 16, dt_rem - 1, &Row8::Cons(v1, &Row8::Cons(v0, row_rev)), h1, b1, f1, t1, total_x)
      },
    }
  }

  fn load_x_and_rmsnorm1(
    x_off: Field, y_off: Field, t_rem: Field, dt: Field, d: Field, total_x: Field,
    hx: DigestP, bx: Buf14, fx: Field, tx: Field, x_rev: &MatRows,
    hn: DigestP, bn: Buf14, fn_: Field, tn: Field, xn_rev: &MatRows
  ) -> (&MatRows, DigestP, &MatRows, DigestP, Field) {
    match t_rem {
      0 => {
        constrain_eq!(fx, 0, "load_x trailing");
        constrain_eq!(tx, total_x, "load_x len");
        constrain_eq!(fn_, 0, "rmsnorm1 trailing");
        constrain_eq!(tn, total_x, "rmsnorm1 len");
        (rev_mat(x_rev, &MatRows::Nil), hx, rev_mat(xn_rev, &MatRows::Nil), hn, y_off)
      },
      _ => {
        let (x_next, row_x, hx1, bx1, fx1, tx1) =
          load_x_row(x_off, dt, &Row8::Nil, hx, bx, fx, tx, total_x);
        let v = row_energy(row_x, d);
        let [y] = hint::<[Field; 1]>("stark.io.read1", (3, y_off));
        check_rmsnorm_rsqrt(d, v, y);
        let (row_n, hn1, bn1, fn1, tn1) =
          rmsnorm_apply_row(row_x, y, &Row8::Nil, hn, bn, fn_, tn, total_x);
        load_x_and_rmsnorm1(
          x_next, y_off + 1, t_rem - 1, dt, d, total_x,
          hx1, bx1, fx1, tx1, &MatRows::Cons(row_x, x_rev),
          hn1, bn1, fn1, tn1, &MatRows::Cons(row_n, xn_rev)
        )
      },
    }
  }

  -- Run RMSNorm 2 on ROM matrix `H1` (`T × D`) producing `H1_norm` in ROM + `root_h1norm`.
  fn rmsnorm_mat(
    mat: &MatRows, y_off: Field, d: Field, total_bytes: Field,
    hn: DigestP, bn: Buf14, fn_: Field, tn: Field, out_rev: &MatRows
  ) -> (&MatRows, DigestP, Field) {
    match *mat {
      MatRows::Nil => {
        constrain_eq!(fn_, 0, "rmsnorm2 trailing");
        constrain_eq!(tn, total_bytes, "rmsnorm2 len");
        (rev_mat(out_rev, &MatRows::Nil), hn, y_off)
      },
      MatRows::Cons(row_x, rest) => {
        let v = row_energy(row_x, d);
        let [y] = hint::<[Field; 1]>("stark.io.read1", (3, y_off));
        check_rmsnorm_rsqrt(d, v, y);
        let (row_n, hn1, bn1, fn1, tn1) =
          rmsnorm_apply_row(row_x, y, &Row8::Nil, hn, bn, fn_, tn, total_bytes);
        rmsnorm_mat(rest, y_off + 1, d, total_bytes, hn1, bn1, fn1, tn1, &MatRows::Cons(row_n, out_rev))
      },
    }
  }

  -- ── Component 2: Freivalds Helpers Over ROM Left-Matrices & `TensorBlobV1` Weights ──

  inline fn dot8_vec5(acc: Vec5, v: Vec8, r: [Vec5; 8]) -> Vec5 {
    let s0 = acc[0] + v[0]*r[0][0] + v[1]*r[1][0] + v[2]*r[2][0] + v[3]*r[3][0]
                    + v[4]*r[4][0] + v[5]*r[5][0] + v[6]*r[6][0] + v[7]*r[7][0];
    let s1 = acc[1] + v[0]*r[0][1] + v[1]*r[1][1] + v[2]*r[2][1] + v[3]*r[3][1]
                    + v[4]*r[4][1] + v[5]*r[5][1] + v[6]*r[6][1] + v[7]*r[7][1];
    let s2 = acc[2] + v[0]*r[0][2] + v[1]*r[1][2] + v[2]*r[2][2] + v[3]*r[3][2]
                    + v[4]*r[4][2] + v[5]*r[5][2] + v[6]*r[6][2] + v[7]*r[7][2];
    let s3 = acc[3] + v[0]*r[0][3] + v[1]*r[1][3] + v[2]*r[2][3] + v[3]*r[3][3]
                    + v[4]*r[4][3] + v[5]*r[5][3] + v[6]*r[6][3] + v[7]*r[7][3];
    let s4 = acc[4] + v[0]*r[0][4] + v[1]*r[1][4] + v[2]*r[2][4] + v[3]*r[3][4]
                    + v[4]*r[4][4] + v[5]*r[5][4] + v[6]*r[6][4] + v[7]*r[7][4];
    [s0, s1, s2, s3, s4]
  }

  inline fn horner8_k5(acc: Vec5, alpha: Vec5, v: Vec8) -> Vec5 {
    let a0 = alpha[0]; let a1 = alpha[1]; let a2 = alpha[2]; let a3 = alpha[3]; let a4 = alpha[4];
    let s0 = (((((((acc[0] * a0 + v[0]) * a0 + v[1]) * a0 + v[2]) * a0 + v[3]) * a0 + v[4]) * a0 + v[5]) * a0 + v[6]) * a0 + v[7];
    let s1 = (((((((acc[1] * a1 + v[0]) * a1 + v[1]) * a1 + v[2]) * a1 + v[3]) * a1 + v[4]) * a1 + v[5]) * a1 + v[6]) * a1 + v[7];
    let s2 = (((((((acc[2] * a2 + v[0]) * a2 + v[1]) * a2 + v[2]) * a2 + v[3]) * a2 + v[4]) * a2 + v[5]) * a2 + v[6]) * a2 + v[7];
    let s3 = (((((((acc[3] * a3 + v[0]) * a3 + v[1]) * a3 + v[2]) * a3 + v[3]) * a3 + v[4]) * a3 + v[5]) * a3 + v[6]) * a3 + v[7];
    let s4 = (((((((acc[4] * a4 + v[0]) * a4 + v[1]) * a4 + v[2]) * a4 + v[3]) * a4 + v[4]) * a4 + v[5]) * a4 + v[6]) * a4 + v[7];
    [s0, s1, s2, s3, s4]
  }

  -- Stream `K × N` INT8 weight matrix ONCE from channel `1` at `base_off`, verifying exact
  -- `TensorBlobV1` (`0xE9 14` `B2M16`) root `== exp_root`, and return `y = W * r_rev(α)`.
  fn stream_weight_blob_y(
    base_off: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5, exp_root: DigestP
  ) -> &FreivaldsCommitted::YChunk8 {
    let k = 16 * k_tiles;
    let n = 16 * n_tiles;
    let total_blob = 64 + k * n;
    let (len0, is_single) = FreivaldsCommitted::b2m_chunk_len(total_blob);
    let h_b0 = Blake2bPacked::b2m_leaf_init_packed([0, 0], len0, is_single);
    let hdr = FreivaldsCommitted::tensor_blob_v1_header(16, 128, k, n);
    let buf0: Buf14 = [hdr[0], hdr[1], hdr[2], hdr[3], hdr[4], hdr[5], hdr[6], hdr[7],
                       wp0(), wp0(), wp0(), wp0(), wp0(), wp0()];
    let (y_fwd, hb) = FreivaldsCommitted::b_pass_blob_int8(
      base_off, 2 * k_tiles, n_tiles, alpha,
      h_b0, buf0, 8, 0, 0, total_blob, &FreivaldsCommitted::DigestList::Nil, 0,
      &FreivaldsCommitted::YChunk8::Nil
    );
    Blake2bPacked::digestp_eq_constrain(hb, exp_root);
    y_fwd
  }

  fn combine_y2(
    va: &FreivaldsCommitted::YChunk8, vb: &FreivaldsCommitted::YChunk8, g: Field,
    acc: &YChunk8
  ) -> &YChunk8 {
    match *va {
      FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
      FreivaldsCommitted::YChunk8::Cons(ca, ra) => match *vb {
        FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
        FreivaldsCommitted::YChunk8::Cons(cb, rb) => {
          let comb = [
            vec5_add(ca[0], vec5_scale(g, cb[0])),
            vec5_add(ca[1], vec5_scale(g, cb[1])),
            vec5_add(ca[2], vec5_scale(g, cb[2])),
            vec5_add(ca[3], vec5_scale(g, cb[3])),
            vec5_add(ca[4], vec5_scale(g, cb[4])),
            vec5_add(ca[5], vec5_scale(g, cb[5])),
            vec5_add(ca[6], vec5_scale(g, cb[6])),
            vec5_add(ca[7], vec5_scale(g, cb[7]))
          ];
          combine_y2(ra, rb, g, &YChunk8::Cons(comb, acc))
        },
      },
    }
  }

  fn combine_y3(
    vq: &FreivaldsCommitted::YChunk8, vk: &FreivaldsCommitted::YChunk8, vv: &FreivaldsCommitted::YChunk8,
    g: Field, g2: Field, acc: &YChunk8
  ) -> &YChunk8 {
    match *vq {
      FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
      FreivaldsCommitted::YChunk8::Cons(cq, rq) => match *vk {
        FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
        FreivaldsCommitted::YChunk8::Cons(ck, rk) => match *vv {
          FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
          FreivaldsCommitted::YChunk8::Cons(cv, rv) => {
            let comb = [
              vec5_add(cq[0], vec5_add(vec5_scale(g, ck[0]), vec5_scale(g2, cv[0]))),
              vec5_add(cq[1], vec5_add(vec5_scale(g, ck[1]), vec5_scale(g2, cv[1]))),
              vec5_add(cq[2], vec5_add(vec5_scale(g, ck[2]), vec5_scale(g2, cv[2]))),
              vec5_add(cq[3], vec5_add(vec5_scale(g, ck[3]), vec5_scale(g2, cv[3]))),
              vec5_add(cq[4], vec5_add(vec5_scale(g, ck[4]), vec5_scale(g2, cv[4]))),
              vec5_add(cq[5], vec5_add(vec5_scale(g, ck[5]), vec5_scale(g2, cv[5]))),
              vec5_add(cq[6], vec5_add(vec5_scale(g, ck[6]), vec5_scale(g2, cv[6]))),
              vec5_add(cq[7], vec5_add(vec5_scale(g, ck[7]), vec5_scale(g2, cv[7])))
            ];
            combine_y3(rq, rk, rv, g, g2, &YChunk8::Cons(comb, acc))
          },
        },
      },
    }
  }

  fn convert_y(va: &FreivaldsCommitted::YChunk8, acc: &YChunk8) -> &YChunk8 {
    match *va {
      FreivaldsCommitted::YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
      FreivaldsCommitted::YChunk8::Cons(c, rest) => convert_y(rest, &YChunk8::Cons(c, acc)),
    }
  }

  -- Compute `z = A_rom * y` walking ROM `MatRows` ONCE (zero re-hashing, zero re-LUT-checking!).
  fn rom_row_ay(r: &Row8, y_ptr: &YChunk8, acc: Vec5) -> Vec5 {
    match *y_ptr {
      YChunk8::Nil => acc,
      YChunk8::Cons(yc, rest) => match *r {
        Row8::Nil => { constrain_eq!(0, 1, "rom_row_ay underflow"); acc },
        Row8::Cons(v, r_rest) => rom_row_ay(r_rest, rest, dot8_vec5(acc, v, yc)),
      },
    }
  }

  fn rom_mat_ay(mat: &MatRows, y_fwd: &YChunk8, z_rev: &ZList) -> &ZList {
    match *mat {
      MatRows::Nil => rev_zlist(z_rev, &ZList::Nil),
      MatRows::Cons(row, rest) => {
        let z_i = rom_row_ay(row, y_fwd, vec5_zero());
        rom_mat_ay(rest, y_fwd, &ZList::Cons(z_i, z_rev))
      },
    }
  }

  -- Stream one `M × N` `Int32` output matrix from channel `2`:
  -- range-check biased `u32`, hash into `== exp_root`, compute `w_i = C[i] · r_rev(α)`,
  -- AND simultaneously quantize `Int32 → INT8` into ROM `MatRows`!
  fn c_quant_row_i32(
    off: Field, nt_rem: Field, q_shift: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, half: [WordP; 8], hh: Field, t_lo: Field, total_c: Field, row_rev: &Row8
  ) -> (Field, Vec5, DigestP, [WordP; 8], Field, Field, &Row8) {
    match nt_rem {
      0 => (off, acc, h, half, hh, t_lo, rev_row8(row_rev, &Row8::Nil)),
      _ => {
        let x0 = hint::<Vec8>("stark.io.read8", (2, off));
        let x1 = hint::<Vec8>("stark.io.read8", (2, off + 8));
        let w: [WordP; 8] = [
          [FreivaldsCommitted::check_i32_bias(x0[0]), FreivaldsCommitted::check_i32_bias(x0[1])],
          [FreivaldsCommitted::check_i32_bias(x0[2]), FreivaldsCommitted::check_i32_bias(x0[3])],
          [FreivaldsCommitted::check_i32_bias(x0[4]), FreivaldsCommitted::check_i32_bias(x0[5])],
          [FreivaldsCommitted::check_i32_bias(x0[6]), FreivaldsCommitted::check_i32_bias(x0[7])],
          [FreivaldsCommitted::check_i32_bias(x1[0]), FreivaldsCommitted::check_i32_bias(x1[1])],
          [FreivaldsCommitted::check_i32_bias(x1[2]), FreivaldsCommitted::check_i32_bias(x1[3])],
          [FreivaldsCommitted::check_i32_bias(x1[4]), FreivaldsCommitted::check_i32_bias(x1[5])],
          [FreivaldsCommitted::check_i32_bias(x1[6]), FreivaldsCommitted::check_i32_bias(x1[7])]
        ];
        let q0: Vec8 = [
          quant_div_shift_i8(x0[0], q_shift), quant_div_shift_i8(x0[1], q_shift),
          quant_div_shift_i8(x0[2], q_shift), quant_div_shift_i8(x0[3], q_shift),
          quant_div_shift_i8(x0[4], q_shift), quant_div_shift_i8(x0[5], q_shift),
          quant_div_shift_i8(x0[6], q_shift), quant_div_shift_i8(x0[7], q_shift)
        ];
        let q1: Vec8 = [
          quant_div_shift_i8(x1[0], q_shift), quant_div_shift_i8(x1[1], q_shift),
          quant_div_shift_i8(x1[2], q_shift), quant_div_shift_i8(x1[3], q_shift),
          quant_div_shift_i8(x1[4], q_shift), quant_div_shift_i8(x1[5], q_shift),
          quant_div_shift_i8(x1[6], q_shift), quant_div_shift_i8(x1[7], q_shift)
        ];
        let acc1 = horner8_k5(acc, alpha, x0);
        let acc2 = horner8_k5(acc1, alpha, x1);
        let (h1, half1, hh1, t1) = FreivaldsCommitted::raw_push8(h, half, hh, t_lo, total_c, w);
        c_quant_row_i32(off + 16, nt_rem - 1, q_shift, alpha, acc2, h1, half1, hh1, t1, total_c,
          &Row8::Cons(q1, &Row8::Cons(q0, row_rev)))
      },
    }
  }

  fn stream_c_quant_loop(
    off: Field, m_rem: Field, nt: Field, q_shift: Field, alpha: Vec5,
    h: DigestP, half: [WordP; 8], hh: Field, t_lo: Field, total_c: Field,
    w_rev: &ZList, mat_rev: &MatRows
  ) -> (&ZList, &MatRows, DigestP) {
    match m_rem {
      0 => {
        constrain_eq!(hh, 0, "c_quant trailing half");
        constrain_eq!(t_lo, total_c, "c_quant len");
        (rev_zlist(w_rev, &ZList::Nil), rev_mat(mat_rev, &MatRows::Nil), h)
      },
      _ => {
        let (o1, wi, h1, half1, hh1, t1, q_row) =
          c_quant_row_i32(off, nt, q_shift, alpha, vec5_zero(), h, half, hh, t_lo, total_c, &Row8::Nil);
        stream_c_quant_loop(o1, m_rem - 1, nt, q_shift, alpha, h1, half1, hh1, t1, total_c,
          &ZList::Cons(wi, w_rev), &MatRows::Cons(q_row, mat_rev))
      },
    }
  }

  fn stream_c_quant(
    base_off: Field, m: Field, nt: Field, q_shift: Field, alpha: Vec5, exp_root: DigestP
  ) -> (&ZList, &MatRows) {
    let total_c = 4 * m * 16 * nt;
    let (ws, mat, hc) = stream_c_quant_loop(
      base_off, m, nt, q_shift, alpha,
      Blake2bPacked::mat_init_packed(), digest_zero(), 0, 0, total_c,
      &ZList::Nil, &MatRows::Nil
    );
    Blake2bPacked::digestp_eq_constrain(hc, exp_root);
    (ws, mat)
  }

  fn check_z_eq_w1(zs: &ZList, ws: &ZList) -> () {
    match *zs {
      ZList::Nil => (),
      ZList::Cons(z, zr) => match *ws {
        ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w1 len"),
        ZList::Cons(w, wr) => { vec5_constrain_eq(z, w); check_z_eq_w1(zr, wr) },
      },
    }
  }

  fn check_z_eq_w2(zs: &ZList, w0: &ZList, w1: &ZList, g: Field) -> () {
    match *zs {
      ZList::Nil => (),
      ZList::Cons(z, zr) => match *w0 {
        ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w2 len0"),
        ZList::Cons(a, ar) => match *w1 {
          ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w2 len1"),
          ZList::Cons(b, br) => {
            vec5_constrain_eq(z, vec5_add(a, vec5_scale(g, b)));
            check_z_eq_w2(zr, ar, br, g)
          },
        },
      },
    }
  }

  fn check_z_eq_w3(zs: &ZList, wq: &ZList, wk: &ZList, wv: &ZList, g: Field, g2: Field) -> () {
    match *zs {
      ZList::Nil => (),
      ZList::Cons(z, zr) => match *wq {
        ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w3 lenq"),
        ZList::Cons(a, ar) => match *wk {
          ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w3 lenk"),
          ZList::Cons(b, br) => match *wv {
            ZList::Nil => constrain_eq!(0, 1, "check_z_eq_w3 lenv"),
            ZList::Cons(c, cr) => {
              vec5_constrain_eq(z, vec5_add(a, vec5_add(vec5_scale(g, b), vec5_scale(g2, c))));
              check_z_eq_w3(zr, ar, br, cr, g, g2)
            },
          },
        },
      },
    }
  }

  -- ── Component 3: Causal Multi-Head Attention + Shift-Invariant 2-Byte 512-Row LUT Softmax ──

  inline fn dot8_scalar(a: Vec8, b: Vec8) -> Field {
    a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
      + a[4]*b[4] + a[5]*b[5] + a[6]*b[6] + a[7]*b[7]
  }

  fn dot_head(q: &Row8, k: &Row8, hd8_rem: Field, acc: Field) -> Field {
    match hd8_rem {
      0 => acc,
      _ => match *q {
        Row8::Nil => { constrain_eq!(0, 1, "dot_head q underflow"); acc },
        Row8::Cons(qv, qr) => match *k {
          Row8::Nil => { constrain_eq!(0, 1, "dot_head k underflow"); acc },
          Row8::Cons(kv, kr) => dot_head(qr, kr, hd8_rem - 1, acc + dot8_scalar(qv, kv)),
        },
      },
    }
  }

  -- Exact `floor(s / score_shift)` producing signed score `u ∈ [-32768, 32767]`.
  fn scale_score(s: Field, score_shift: Field) -> Field {
    let u = s + 32768 * score_shift;
    let (qu, rem) = hint::<(Field, Field)>("ixcc.divmod", (u, score_shift));
    let _ = check_u16(qu);
    check_u32(rem);
    check_u32(score_shift - 1 - rem);
    constrain_eq!(qu * score_shift + rem, u, "tb scale_score divmod");
    qu - 32768
  }

  -- Pass 1 over keys `j = 0..i`: score `s_j = Q[i]·K[j]`, verify `d_j = m - u_j >= 0`,
  -- accumulate `hit_max`, evaluate 2-byte LUT `exp(-(m - u_j)/256)`, and sum `Z`.
  fn softmax_exp_pass(
    q_slice: &Row8, k_mat: &MatRows, h_skip: Field, hd8: Field, score_shift: Field,
    m: Field, len_rem: Field, hit_acc: Field, z_acc: Field, e_rev: &FList
  ) -> (Field, Field, &FList) {
    match len_rem {
      0 => (hit_acc, z_acc, rev_flist(e_rev, &FList::Nil)),
      _ => match *k_mat {
        MatRows::Nil => { constrain_eq!(0, 1, "softmax k_mat underflow"); (hit_acc, z_acc, &FList::Nil) },
        MatRows::Cons(k_row, k_rest) => {
          let k_slice = skip_row8(k_row, h_skip);
          let s = dot_head(q_slice, k_slice, hd8, 0);
          let u = scale_score(s, score_shift);
          let d = m - u;
          let (d_lo, d_hi) = check_u16(d); -- proves `0 <= d < 65536`!
          let hit_next = hit_acc + Fields::is_zero(d);
          let e_raw = TransformerLuts::exp_hi(d_hi) * TransformerLuts::exp_lo(d_lo);
          let (ej, erem) = hint::<(Field, Field)>("ixcc.divmod", (e_raw, 65536));
          check_u32(ej);
          let _ = check_u16(erem);
          constrain_eq!(ej * 65536 + erem, e_raw, "tb softmax exp div65536");
          softmax_exp_pass(q_slice, k_rest, h_skip, hd8, score_shift, m,
            len_rem - 1, hit_next, z_acc + ej, &FList::Cons(ej, e_rev))
        },
      },
    }
  }

  -- Pass 2 over `e_0..e_i`: compute exact normalized weights `p_j = floor(256 * e_j / Z)`!
  fn softmax_norm_pass(e_fwd: &FList, z_sum: Field, p_rev: &FList) -> &FList {
    match *e_fwd {
      FList::Nil => rev_flist(p_rev, &FList::Nil),
      FList::Cons(ej, rest) => {
        let num = 256 * ej;
        let (pj, rem) = hint::<(Field, Field)>("ixcc.divmod", (num, z_sum));
        let _ = check_u16(pj);
        check_u32(rem);
        check_u32(z_sum - 1 - rem);
        constrain_eq!(pj * z_sum + rem, num, "tb softmax norm divmod");
        softmax_norm_pass(rest, z_sum, &FList::Cons(pj, p_rev))
      },
    }
  }

  -- Weighted sum of one 8-element value chunk across `j = 0..i` using `p_fwd` and `v_mat`.
  fn attn_val_chunk(p_fwd: &FList, v_mat: &MatRows, chunk_skip: Field, acc: Vec8) -> Vec8 {
    match *p_fwd {
      FList::Nil => acc,
      FList::Cons(pj, p_rest) => match *v_mat {
        MatRows::Nil => { constrain_eq!(0, 1, "attn_val_chunk v underflow"); acc },
        MatRows::Cons(v_row, v_rest) => match *(skip_row8(v_row, chunk_skip)) {
          Row8::Nil => { constrain_eq!(0, 1, "attn_val_chunk row underflow"); acc },
          Row8::Cons(vv, _) => {
            let acc1: Vec8 = [
              acc[0] + pj * vv[0], acc[1] + pj * vv[1], acc[2] + pj * vv[2], acc[3] + pj * vv[3],
              acc[4] + pj * vv[4], acc[5] + pj * vv[5], acc[6] + pj * vv[6], acc[7] + pj * vv[7]
            ];
            attn_val_chunk(p_rest, v_rest, chunk_skip, acc1)
          },
        },
      },
    }
  }

  fn attn_head_chunks(
    p_fwd: &FList, v_mat: &MatRows, chunk_skip: Field, hd8_rem: Field, row_rev: &Row8
  ) -> &Row8 {
    match hd8_rem {
      0 => row_rev,
      _ => {
        let s = attn_val_chunk(p_fwd, v_mat, chunk_skip, vec8_zero());
        let q: Vec8 = [
          quant_div256_i8(s[0]), quant_div256_i8(s[1]), quant_div256_i8(s[2]), quant_div256_i8(s[3]),
          quant_div256_i8(s[4]), quant_div256_i8(s[5]), quant_div256_i8(s[6]), quant_div256_i8(s[7])
        ];
        attn_head_chunks(p_fwd, v_mat, chunk_skip + 1, hd8_rem - 1, &Row8::Cons(q, row_rev))
      },
    }
  }

  fn attn_token_heads(
    q_row: &Row8, k_mat: &MatRows, v_mat: &MatRows,
    h_skip: Field, h_rem: Field, hd8: Field, score_shift: Field,
    causal_len: Field, max_off: Field, row_rev: &Row8
  ) -> (&Row8, Field) {
    match h_rem {
      0 => (rev_row8(row_rev, &Row8::Nil), max_off),
      _ => {
        let q_slice = skip_row8(q_row, h_skip);
        let [m] = hint::<[Field; 1]>("stark.io.read1", (3, max_off));
        let (hit_max, z_sum, e_fwd) =
          softmax_exp_pass(q_slice, k_mat, h_skip, hd8, score_shift, m, causal_len, 0, 0, &FList::Nil);
        -- Exact max proof: `hit_max != 0` via Goldilocks inverse!
        let inv_hit = hint::<Field>("goldilocks.inverse", hit_max);
        constrain_eq!(hit_max * inv_hit, 1, "tb softmax exact max hit_max!=0");
        let p_fwd = softmax_norm_pass(e_fwd, z_sum, &FList::Nil);
        let row_rev1 = attn_head_chunks(p_fwd, v_mat, h_skip, hd8, row_rev);
        attn_token_heads(q_row, k_mat, v_mat, h_skip + hd8, h_rem - 1, hd8, score_shift,
          causal_len, max_off + 1, row_rev1)
      },
    }
  }

  -- Hash a `Row8` (with even number of `Vec8`s) into streaming `matInitDigest`.
  fn hash_row8(
    r: &Row8, h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_bytes: Field
  ) -> (DigestP, Buf14, Field, Field) {
    match *r {
      Row8::Nil => (h, buf, fill, t_lo),
      Row8::Cons(v0, rest0) => match *rest0 {
        Row8::Nil => { constrain_eq!(0, 1, "hash_row8 odd chunks"); (h, buf, fill, t_lo) },
        Row8::Cons(v1, rest1) => {
          let w0 = int8_pack8(v0);
          let w1 = int8_pack8(v1);
          let (h1, b1, f1, t1) = FreivaldsCommitted::raw_push2(h, buf, fill, t_lo, total_bytes, w0, w1);
          hash_row8(rest1, h1, b1, f1, t1, total_bytes)
        },
      },
    }
  }

  fn causal_attn_all(
    q_cur: &MatRows, k_mat: &MatRows, v_mat: &MatRows,
    causal_len: Field, n_heads: Field, hd8: Field, score_shift: Field, max_off: Field,
    total_bytes: Field, h: DigestP, buf: Buf14, fill: Field, t_lo: Field, out_rev: &MatRows
  ) -> (&MatRows, DigestP, Field) {
    match *q_cur {
      MatRows::Nil => {
        constrain_eq!(fill, 0, "attn hash trailing");
        constrain_eq!(t_lo, total_bytes, "attn hash len");
        (rev_mat(out_rev, &MatRows::Nil), h, max_off)
      },
      MatRows::Cons(q_row, q_rest) => {
        let (attn_row, max_next) = attn_token_heads(
          q_row, k_mat, v_mat, 0, n_heads, hd8, score_shift, causal_len, max_off, &Row8::Nil
        );
        let (h1, b1, f1, t1) = hash_row8(attn_row, h, buf, fill, t_lo, total_bytes);
        causal_attn_all(
          q_rest, k_mat, v_mat, causal_len + 1, n_heads, hd8, score_shift, max_next,
          total_bytes, h1, b1, f1, t1, &MatRows::Cons(attn_row, out_rev)
        )
      },
    }
  }

  -- Standalone unit/negative-control entrypoint for one 4-element Softmax row!
  fn verify_softmax4(u: [Field; 4], m: Field, exp_p: [Field; 4]) -> Field {
    let d0 = m - u[0]; let (l0, h0) = check_u16(d0);
    let d1 = m - u[1]; let (l1, h1) = check_u16(d1);
    let d2 = m - u[2]; let (l2, h2) = check_u16(d2);
    let d3 = m - u[3]; let (l3, h3) = check_u16(d3);
    let hit = Fields::is_zero(d0) + Fields::is_zero(d1) + Fields::is_zero(d2) + Fields::is_zero(d3);
    let inv_hit = hint::<Field>("goldilocks.inverse", hit);
    constrain_eq!(hit * inv_hit, 1, "softmax4 exact max");
    let er0 = TransformerLuts::exp_hi(h0) * TransformerLuts::exp_lo(l0);
    let (e0, r0) = hint::<(Field, Field)>("ixcc.divmod", (er0, 65536));
    check_u32(e0); let _ = check_u16(r0); constrain_eq!(e0 * 65536 + r0, er0, "sm4 e0");
    let er1 = TransformerLuts::exp_hi(h1) * TransformerLuts::exp_lo(l1);
    let (e1, r1) = hint::<(Field, Field)>("ixcc.divmod", (er1, 65536));
    check_u32(e1); let _ = check_u16(r1); constrain_eq!(e1 * 65536 + r1, er1, "sm4 e1");
    let er2 = TransformerLuts::exp_hi(h2) * TransformerLuts::exp_lo(l2);
    let (e2, r2) = hint::<(Field, Field)>("ixcc.divmod", (er2, 65536));
    check_u32(e2); let _ = check_u16(r2); constrain_eq!(e2 * 65536 + r2, er2, "sm4 e2");
    let er3 = TransformerLuts::exp_hi(h3) * TransformerLuts::exp_lo(l3);
    let (e3, r3) = hint::<(Field, Field)>("ixcc.divmod", (er3, 65536));
    check_u32(e3); let _ = check_u16(r3); constrain_eq!(e3 * 65536 + r3, er3, "sm4 e3");
    let z = e0 + e1 + e2 + e3;
    let (p0, q0) = hint::<(Field, Field)>("ixcc.divmod", (256 * e0, z));
    let _ = check_u16(p0); check_u32(q0); check_u32(z - 1 - q0); constrain_eq!(p0 * z + q0, 256 * e0, "sm4 p0");
    let (p1, q1) = hint::<(Field, Field)>("ixcc.divmod", (256 * e1, z));
    let _ = check_u16(p1); check_u32(q1); check_u32(z - 1 - q1); constrain_eq!(p1 * z + q1, 256 * e1, "sm4 p1");
    let (p2, q2) = hint::<(Field, Field)>("ixcc.divmod", (256 * e2, z));
    let _ = check_u16(p2); check_u32(q2); check_u32(z - 1 - q2); constrain_eq!(p2 * z + q2, 256 * e2, "sm4 p2");
    let (p3, q3) = hint::<(Field, Field)>("ixcc.divmod", (256 * e3, z));
    let _ = check_u16(p3); check_u32(q3); check_u32(z - 1 - q3); constrain_eq!(p3 * z + q3, 256 * e3, "sm4 p3");
    constrain_eq!(p0, exp_p[0], "sm4 exp0");
    constrain_eq!(p1, exp_p[1], "sm4 exp1");
    constrain_eq!(p2, exp_p[2], "sm4 exp2");
    constrain_eq!(p3, exp_p[3], "sm4 exp3");
    1
  }

  -- ── Component 4 & 5: Residual & SwiGLU/GeLU Helpers Over ROM `MatRows` ──

  fn residual_row(a: &Row8, b: &Row8, out_rev: &Row8) -> &Row8 {
    match *a {
      Row8::Nil => rev_row8(out_rev, &Row8::Nil),
      Row8::Cons(av, ar) => match *b {
        Row8::Nil => { constrain_eq!(0, 1, "residual_row len"); &Row8::Nil },
        Row8::Cons(bv, br) => {
          let r: Vec8 = [
            residual_half_i8(av[0], bv[0]), residual_half_i8(av[1], bv[1]),
            residual_half_i8(av[2], bv[2]), residual_half_i8(av[3], bv[3]),
            residual_half_i8(av[4], bv[4]), residual_half_i8(av[5], bv[5]),
            residual_half_i8(av[6], bv[6]), residual_half_i8(av[7], bv[7])
          ];
          residual_row(ar, br, &Row8::Cons(r, out_rev))
        },
      },
    }
  }

  fn residual_mat(a: &MatRows, b: &MatRows, out_rev: &MatRows) -> &MatRows {
    match *a {
      MatRows::Nil => rev_mat(out_rev, &MatRows::Nil),
      MatRows::Cons(ar, a_rest) => match *b {
        MatRows::Nil => { constrain_eq!(0, 1, "residual_mat len"); &MatRows::Nil },
        MatRows::Cons(br, b_rest) => {
          let rr = residual_row(ar, br, &Row8::Nil);
          residual_mat(a_rest, b_rest, &MatRows::Cons(rr, out_rev))
        },
      },
    }
  }

  fn residual_and_hash_mat(
    a: &MatRows, b: &MatRows, total_bytes: Field,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field
  ) -> DigestP {
    match *a {
      MatRows::Nil => {
        constrain_eq!(fill, 0, "final out trailing");
        constrain_eq!(t_lo, total_bytes, "final out len");
        h
      },
      MatRows::Cons(ar, a_rest) => match *b {
        MatRows::Nil => { constrain_eq!(0, 1, "residual_hash len"); h },
        MatRows::Cons(br, b_rest) => {
          let rr = residual_row(ar, br, &Row8::Nil);
          let (h1, b1, f1, t1) = hash_row8(rr, h, buf, fill, t_lo, total_bytes);
          residual_and_hash_mat(a_rest, b_rest, total_bytes, h1, b1, f1, t1)
        },
      },
    }
  }

  fn ffn_act_row(act_mode: Field, g: &Row8, u: &Row8, out_rev: &Row8) -> &Row8 {
    match *g {
      Row8::Nil => rev_row8(out_rev, &Row8::Nil),
      Row8::Cons(gv, gr) => match *u {
        Row8::Nil => { constrain_eq!(0, 1, "ffn_act_row len"); &Row8::Nil },
        Row8::Cons(uv, ur) => {
          let r: Vec8 = [
            ffn_gate_up_elem(act_mode, gv[0], uv[0]), ffn_gate_up_elem(act_mode, gv[1], uv[1]),
            ffn_gate_up_elem(act_mode, gv[2], uv[2]), ffn_gate_up_elem(act_mode, gv[3], uv[3]),
            ffn_gate_up_elem(act_mode, gv[4], uv[4]), ffn_gate_up_elem(act_mode, gv[5], uv[5]),
            ffn_gate_up_elem(act_mode, gv[6], uv[6]), ffn_gate_up_elem(act_mode, gv[7], uv[7])
          ];
          ffn_act_row(act_mode, gr, ur, &Row8::Cons(r, out_rev))
        },
      },
    }
  }

  fn ffn_act_and_hash_mat(
    act_mode: Field, g_mat: &MatRows, u_mat: &MatRows, total_bytes: Field,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, out_rev: &MatRows
  ) -> (&MatRows, DigestP) {
    match *g_mat {
      MatRows::Nil => {
        constrain_eq!(fill, 0, "ffn_mid trailing");
        constrain_eq!(t_lo, total_bytes, "ffn_mid len");
        (rev_mat(out_rev, &MatRows::Nil), h)
      },
      MatRows::Cons(gr, g_rest) => match *u_mat {
        MatRows::Nil => { constrain_eq!(0, 1, "ffn_act_mat len"); (&MatRows::Nil, h) },
        MatRows::Cons(ur, u_rest) => {
          let mr = ffn_act_row(act_mode, gr, ur, &Row8::Nil);
          let (h1, b1, f1, t1) = hash_row8(mr, h, buf, fill, t_lo, total_bytes);
          ffn_act_and_hash_mat(act_mode, g_rest, u_rest, total_bytes, h1, b1, f1, t1,
            &MatRows::Cons(mr, out_rev))
        },
      },
    }
  }

  -- ── Master End-to-End Certified Transformer Block Entrypoint ──
  -- Covers BOTH mini-transformer (`t_tiles=1, d_tiles=1, ff_tiles=2, n_heads=2`) AND
  -- GPT-2-layer scale (`t_tiles ∈ {1,4,8,32}, d_tiles=48, ff_tiles=192, n_heads=12`)!
  fn verify_transformer_block(
    t_tiles: Field, d_tiles: Field, ff_tiles: Field, n_heads: Field,
    q_shift: Field, score_shift: Field, act_mode: Field,
    root_x: DigestP, root_weights: DigestP, root_out: DigestP
  ) -> Field {
    check_u32(t_tiles - 1); check_u32(d_tiles - 1); check_u32(ff_tiles - 1);
    check_u32(n_heads - 1); check_u32(q_shift - 1); check_u32(score_shift - 1);
    constrain_eq!(act_mode * (act_mode - 1), 0, "tb act_mode boolean");
    let t  = 16 * t_tiles;
    let d  = 16 * d_tiles;
    let ff = 16 * ff_tiles;
    -- Check `n_heads` divides `2 * d_tiles` (`d / 8`), giving `hd8 = head_dim / 8`
    let (hd8, hd_rem) = hint::<(Field, Field)>("ixcc.divmod", (2 * d_tiles, n_heads));
    check_u32(hd8 - 1);
    constrain_eq!(hd_rem, 0, "tb n_heads must divide d/8");
    constrain_eq!(hd8 * n_heads, 2 * d_tiles, "tb hd8 * n_heads == d/8");

    -- Read pre-committed 7 `TensorBlobV1` weight roots + 7 `Int32` projection roots from ch3
    let rwq   = read_digest_ch3(0);
    let rwk   = read_digest_ch3(16);
    let rwv   = read_digest_ch3(32);
    let rwo   = read_digest_ch3(48);
    let rwg   = read_digest_ch3(64);
    let rwu   = read_digest_ch3(80);
    let rwd   = read_digest_ch3(96);
    let rq    = read_digest_ch3(112);
    let rk    = read_digest_ch3(128);
    let rv    = read_digest_ch3(144);
    let ro    = read_digest_ch3(160);
    let rgate = read_digest_ch3(176);
    let rup   = read_digest_ch3(192);
    let rdown = read_digest_ch3(208);

    -- Bind all 7 `TensorBlobV1` weight roots to the public `root_weights` manifest!
    let computed_rw = hash_weight_manifest7(rwq, rwk, rwv, rwo, rwg, rwu, rwd);
    Blake2bPacked::digestp_eq_constrain(computed_rw, root_weights);

    -- Phase 1: Load `X` ONCE (`== root_x`) + Pre-Attn Algebraic RMSNorm → `X_norm` + `root_xnorm`
    let (x_mat, hx, xnorm_mat, root_xnorm, ch3_off1) = load_x_and_rmsnorm1(
      0, 224, t, d_tiles, d, t * d,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, &MatRows::Nil,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, &MatRows::Nil
    );
    Blake2bPacked::digestp_eq_constrain(hx, root_x);

    -- Phase 2: Batched Q/K/V Right-Freivalds (`X_norm` walked ONCE, `W_Q/K/V` exact `TensorBlobV1`!)
    let d_qkv1 = Blake2bPacked::fs_commit_matmul_meta(10, t, d, d, root_xnorm, rwq, rq);
    let d_qkv2 = Blake2bPacked::fs_commit_matmul_meta(11, t, d, d, d_qkv1, rwk, rk);
    let d_qkv3 = Blake2bPacked::fs_commit_matmul_meta(12, t, d, d, d_qkv2, rwv, rv);
    let alpha_qkv = Blake2bPacked::fs_squeeze5_gl(d_qkv3);
    let gamma_qkv = (Blake2bPacked::fs_squeeze5_gl(d_qkv1))[0];
    let gamma_qkv2 = gamma_qkv * gamma_qkv;
    let w_dd = d * d;
    let o_td = t * d;
    let yq = stream_weight_blob_y(0,        d_tiles, d_tiles, alpha_qkv, rwq);
    let yk = stream_weight_blob_y(w_dd,     d_tiles, d_tiles, alpha_qkv, rwk);
    let yv = stream_weight_blob_y(2 * w_dd, d_tiles, d_tiles, alpha_qkv, rwv);
    let y_qkv = combine_y3(yq, yk, yv, gamma_qkv, gamma_qkv2, &YChunk8::Nil);
    let z_qkv = rom_mat_ay(xnorm_mat, y_qkv, &ZList::Nil);
    let (wq_v, q_mat) = stream_c_quant(0,        t, d_tiles, q_shift, alpha_qkv, rq);
    let (wk_v, k_mat) = stream_c_quant(o_td,     t, d_tiles, q_shift, alpha_qkv, rk);
    let (wv_v, v_mat) = stream_c_quant(2 * o_td, t, d_tiles, q_shift, alpha_qkv, rv);
    check_z_eq_w3(z_qkv, wq_v, wk_v, wv_v, gamma_qkv, gamma_qkv2);

    -- Phase 3: Causal Multi-Head Attention + Shift-Invariant 2-Byte `512`-Row LUT Softmax
    let (attn_mat, root_attn, ch3_off2) = causal_attn_all(
      q_mat, k_mat, v_mat, 1, n_heads, hd8, score_shift, ch3_off1, t * d,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, &MatRows::Nil
    );

    -- Phase 4: O-Projection Certified Freivalds + Residual 1 + Pre-FFN Algebraic RMSNorm
    let d_o = Blake2bPacked::fs_commit_matmul_meta(14, t, d, d, root_attn, rwo, ro);
    let alpha_o = Blake2bPacked::fs_squeeze5_gl(d_o);
    let yo_raw = stream_weight_blob_y(3 * w_dd, d_tiles, d_tiles, alpha_o, rwo);
    let yo = convert_y(yo_raw, &YChunk8::Nil);
    let z_o = rom_mat_ay(attn_mat, yo, &ZList::Nil);
    let (wo_v, o_mat) = stream_c_quant(3 * o_td, t, d_tiles, q_shift, alpha_o, ro);
    check_z_eq_w1(z_o, wo_v);
    let h1_mat = residual_mat(x_mat, o_mat, &MatRows::Nil);
    let (h1norm_mat, root_h1norm, _) = rmsnorm_mat(
      h1_mat, ch3_off2, d, t * d,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, &MatRows::Nil
    );

    -- Phase 5: Batched Gate/Up Right-Freivalds (`H1_norm` walked ONCE!) + SwiGLU/GeLU LUT
    let d_g = Blake2bPacked::fs_commit_matmul_meta(15, t, d, ff, root_h1norm, rwg, rgate);
    let d_u = Blake2bPacked::fs_commit_matmul_meta(16, t, d, ff, d_g, rwu, rup);
    let alpha_gu = Blake2bPacked::fs_squeeze5_gl(d_u);
    let gamma_gu = (Blake2bPacked::fs_squeeze5_gl(d_g))[0];
    let w_dff = d * ff;
    let o_tff = t * ff;
    let yg = stream_weight_blob_y(4 * w_dd,          d_tiles, ff_tiles, alpha_gu, rwg);
    let yu = stream_weight_blob_y(4 * w_dd + w_dff,  d_tiles, ff_tiles, alpha_gu, rwu);
    let y_gu = combine_y2(yg, yu, gamma_gu, &YChunk8::Nil);
    let z_gu = rom_mat_ay(h1norm_mat, y_gu, &ZList::Nil);
    let (wg_v, gate_mat) = stream_c_quant(4 * o_td,         t, ff_tiles, q_shift, alpha_gu, rgate);
    let (wu_v, up_mat)   = stream_c_quant(4 * o_td + o_tff, t, ff_tiles, q_shift, alpha_gu, rup);
    check_z_eq_w2(z_gu, wg_v, wu_v, gamma_gu);
    let (ffn_mat, root_ffn) = ffn_act_and_hash_mat(
      act_mode, gate_mat, up_mat, t * ff,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, &MatRows::Nil
    );

    -- Phase 6: Down-Projection Certified Freivalds + Residual 2 + Output Commitment Binding
    let d_dn = Blake2bPacked::fs_commit_matmul_meta(17, t, ff, d, root_ffn, rwd, rdown);
    let alpha_dn = Blake2bPacked::fs_squeeze5_gl(d_dn);
    let ydn_raw = stream_weight_blob_y(4 * w_dd + 2 * w_dff, ff_tiles, d_tiles, alpha_dn, rwd);
    let ydn = convert_y(ydn_raw, &YChunk8::Nil);
    let z_dn = rom_mat_ay(ffn_mat, ydn, &ZList::Nil);
    let (wdn_v, down_mat) = stream_c_quant(4 * o_td + 2 * o_tff, t, d_tiles, q_shift, alpha_dn, rdown);
    check_z_eq_w1(z_dn, wdn_v);
    let computed_out = residual_and_hash_mat(
      h1_mat, down_mat, t * d,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0
    );
    Blake2bPacked::digestp_eq_constrain(computed_out, root_out);
    1
  }
}
⟧

def program : Modules.Program F :=
  (Aiur.Library.U8.source.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Matmul.Blake2bPacked.declarations
    |>.append zkmlLutsNat
    |>.append transformerLutsNat
    |>.append freivaldsCommittedDecls
    |>.append declarations).toField F

def publicEntries : List String := [
  "TransformerBlock::verify_transformer_block",
  "TransformerBlock::verify_rmsnorm_row16",
  "TransformerBlock::verify_softmax4",
  "TransformerBlock::eval_silu_pwq"
]

end IxCCAiurZkml.Transformer.Block
