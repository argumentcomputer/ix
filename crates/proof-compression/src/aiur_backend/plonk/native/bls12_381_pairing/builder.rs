//! Dual-mode PLONK-SCS (`ix-aiur-scs-v1`) circuit and witness builder over
//! BLS12-381 `Fr` with dual-table BSB22 LogUp range checks (`u{logup_bits}` +
//! tagged `u8` table via quadratic pole separation `X^2 + X + t`).
//!
//! A single synthesis function drives three modes with identical wire and gate
//! layouts by construction:
//! - [`BuilderMode::ConstraintsOnly`]: emits a validated [`ScsFile<Bls12381>`]
//!   without witness values.
//! - [`BuilderMode::WitnessOnly`]: computes the exact `Input` wire vector
//!   `Vec<Fr>` (`0..scs.cells`) while checking every pre-commitment gate and
//!   range bound inline.
//! - [`BuilderMode::Both`]: builds both simultaneously and cross-checks every
//!   gate as it is emitted.

use super::super::scs_file::{
  PackedGate, SEL_L, SEL_M, SEL_O, SEL_R, ScsBuilder, ScsFile, WireHint,
};
use crate::aiur_backend::plonk::scs::Table;
use crate::kzg::curve::Bls12381;
use ark_bls12_381::Fr;
use ark_ff::{AdditiveGroup, Field, Zero};
use std::collections::HashMap;

const U8_TABLE_SIZE: usize = 256;

/// Execution mode of [`PlonkScsBuilder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuilderMode {
  ConstraintsOnly,
  WitnessOnly,
  Both,
}

/// Logical pre-remapping wire identifier.
///
/// `Input` wires form the contiguous prefix `0..cells` in exact allocation
/// order across all [`BuilderMode`] variants; `PreSolved` wires follow at
/// `cells..cells + num_pre_solved`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Wire {
  Input(u32),
  PreSolved(u32),
}

#[derive(Clone, Copy, Debug)]
struct RawGate {
  a: Wire,
  b: Wire,
  c: Wire,
  sel: u8,
  alpha_id: u32,
  beta_id: u32,
  omega_id: u32,
  qc: i8,
}

#[derive(Clone, Copy, Debug)]
enum RawPreHint {
  Solve { gate: u32 },
}

/// Circuit + witness builder targeting [`ScsFile<Bls12381>`] (`outputs = 0`).
pub struct PlonkScsBuilder {
  mode: BuilderMode,
  num_public: usize,
  logup_bits: u32,
  table_size: usize,

  num_inputs: u32,
  num_pre_solved: u32,

  /// Pre-commitment witness values (populated in `WitnessOnly` / `Both`).
  input_vals: Vec<Fr>,
  pre_solved_vals: Vec<Fr>,

  /// Pre-commitment constraint data (populated in `ConstraintsOnly` / `Both`).
  coeffs: Vec<Fr>,
  coeff_map: HashMap<Fr, u32>,
  pre_gates: Vec<RawGate>,
  pre_hints: Vec<RawPreHint>,

  /// Committed `u{logup_bits}` range-check query input wire indices.
  range_queries: Vec<u32>,
  /// Multiplicity histogram over `0..table_size` (populated in witness mode).
  table_mults: Vec<u64>,

  /// Committed `u8` (`[0, 256)`) range-check query input wire indices (checked
  /// against pole `gamma^2 + gamma + t` disjoint from linear `gamma + t`).
  u8_queries: Vec<u32>,
  /// Multiplicity histogram over `0..256` (populated in witness mode).
  u8_mults: Vec<u64>,

  /// Cached `1` and `0` wires.
  w_one: Wire,
  w_zero: Wire,

  /// First constraint/witness violation captured in witness mode.
  first_error: Option<String>,
}

impl PlonkScsBuilder {
  /// Create a new builder with `num_public` public inputs (wires `0..num_public`)
  /// and a BSB22 LogUp range-check table of `1 << logup_bits` entries
  /// (`logup_bits` in `1..=16`; production BLS12-381 uses `16`) plus a 256-entry
  /// `u8` table.
  pub fn new(mode: BuilderMode, num_public: usize, logup_bits: u32) -> Self {
    assert!(num_public >= 1, "PLONK-SCS requires at least 1 public input");
    assert!(
      (1..=16).contains(&logup_bits),
      "logup_bits must be in 1..=16, got {logup_bits}"
    );
    let table_size = 1usize << logup_bits;
    let has_wit = !matches!(mode, BuilderMode::ConstraintsOnly);
    let rec = !matches!(mode, BuilderMode::WitnessOnly);

    let mut coeffs = Vec::new();
    let mut coeff_map = HashMap::new();
    if rec {
      for c in [Fr::ONE, -Fr::ONE, Fr::from(2u64), -Fr::from(2u64)] {
        let id = u32::try_from(coeffs.len()).expect("coeffs fit u32");
        coeffs.push(c);
        coeff_map.insert(c, id);
      }
    }

    let mut b = Self {
      mode,
      num_public,
      logup_bits,
      table_size,
      num_inputs: u32::try_from(num_public).expect("publics fit u32"),
      num_pre_solved: 0,
      input_vals: if has_wit { vec![Fr::ZERO; num_public] } else { Vec::new() },
      pre_solved_vals: Vec::new(),
      coeffs,
      coeff_map,
      pre_gates: Vec::new(),
      pre_hints: Vec::new(),
      range_queries: Vec::new(),
      table_mults: if has_wit { vec![0u64; table_size] } else { Vec::new() },
      u8_queries: Vec::new(),
      u8_mults: if has_wit { vec![0u64; U8_TABLE_SIZE] } else { Vec::new() },
      w_one: Wire::PreSolved(0),
      w_zero: Wire::PreSolved(1),
      first_error: None,
    };

    // Gate 0: 1 * w_one - 1 = 0  =>  w_one = 1.
    let w_one = b.alloc_pre_solved_with_gate(
      |b| {
        let c1 = b.intern_coeff(Fr::ONE);
        RawGate {
          a: Wire::PreSolved(0),
          b: Wire::PreSolved(0),
          c: Wire::PreSolved(0),
          sel: SEL_L,
          alpha_id: c1,
          beta_id: c1,
          omega_id: c1,
          qc: -1,
        }
      },
      || Fr::ONE,
    );
    // Gate 1: 1 * w_zero = 0  =>  w_zero = 0.
    let w_zero = b.alloc_pre_solved_with_gate(
      |b| {
        let c1 = b.intern_coeff(Fr::ONE);
        RawGate {
          a: Wire::PreSolved(1),
          b: Wire::PreSolved(1),
          c: Wire::PreSolved(1),
          sel: SEL_L,
          alpha_id: c1,
          beta_id: c1,
          omega_id: c1,
          qc: 0,
        }
      },
      || Fr::ZERO,
    );
    b.w_one = w_one;
    b.w_zero = w_zero;
    b
  }

  pub fn constraints_only(num_public: usize, logup_bits: u32) -> Self {
    Self::new(BuilderMode::ConstraintsOnly, num_public, logup_bits)
  }

  pub fn witness_only(num_public: usize, logup_bits: u32) -> Self {
    Self::new(BuilderMode::WitnessOnly, num_public, logup_bits)
  }

  pub fn both(num_public: usize, logup_bits: u32) -> Self {
    Self::new(BuilderMode::Both, num_public, logup_bits)
  }

  #[inline]
  pub const fn mode(&self) -> BuilderMode {
    self.mode
  }

  #[inline]
  pub const fn has_witness(&self) -> bool {
    !matches!(self.mode, BuilderMode::ConstraintsOnly)
  }

  #[inline]
  pub const fn record_constraints(&self) -> bool {
    !matches!(self.mode, BuilderMode::WitnessOnly)
  }

  #[inline]
  pub const fn logup_bits(&self) -> u32 {
    self.logup_bits
  }

  #[inline]
  pub const fn table_size(&self) -> usize {
    self.table_size
  }

  #[inline]
  pub const fn one(&self) -> Wire {
    self.w_one
  }

  #[inline]
  pub const fn zero(&self) -> Wire {
    self.w_zero
  }

  #[inline]
  pub fn public_wire(&self, idx: usize) -> Wire {
    assert!(idx < self.num_public, "public wire index out of range");
    Wire::Input(u32::try_from(idx).expect("fits u32"))
  }

  /// Set public input `idx` (`0..num_public`) in witness-bearing modes.
  pub fn set_public(&mut self, idx: usize, val: Fr) {
    assert!(idx < self.num_public, "public index out of range");
    if self.has_witness() {
      self.input_vals[idx] = val;
    }
  }

  /// Read the witness value of `wire` (returns `None` in `ConstraintsOnly`).
  #[inline]
  pub fn value(&self, wire: Wire) -> Option<Fr> {
    if !self.has_witness() {
      return None;
    }
    Some(match wire {
      Wire::Input(i) => self.input_vals[i as usize],
      Wire::PreSolved(i) => self.pre_solved_vals[i as usize],
    })
  }

  #[inline]
  pub fn record_error(&mut self, msg: impl Into<String>) {
    if self.first_error.is_none() {
      self.first_error = Some(msg.into());
    }
  }

  #[inline]
  pub fn num_pre_gates(&self) -> usize {
    self.pre_gates.len()
  }

  #[inline]
  pub fn num_range_queries(&self) -> usize {
    self.range_queries.len() + self.u8_queries.len()
  }

  /// Intern a non-zero coefficient into `self.coeffs`.
  fn intern_coeff(&mut self, c: Fr) -> u32 {
    if !self.record_constraints() {
      return 0;
    }
    debug_assert!(!c.is_zero(), "zero coefficient forbidden in ix-aiur-scs-v1");
    if let Some(&id) = self.coeff_map.get(&c) {
      return id;
    }
    let id = u32::try_from(self.coeffs.len()).expect("coeffs fit u32");
    self.coeffs.push(c);
    self.coeff_map.insert(c, id);
    id
  }

  /// Allocate a private `Input` wire (in `0..cells`).
  pub fn alloc_input(&mut self, val: impl FnOnce() -> Fr) -> Wire {
    let idx = self.num_inputs;
    self.num_inputs = self.num_inputs.checked_add(1).expect("input wire u32");
    if self.has_witness() {
      self.input_vals.push(val());
    }
    Wire::Input(idx)
  }

  /// Allocate a `PreSolved` wire defined by the gate pushed by `make_gate`.
  fn alloc_pre_solved_with_gate(
    &mut self,
    make_gate: impl FnOnce(&mut Self) -> RawGate,
    val: impl FnOnce() -> Fr,
  ) -> Wire {
    let idx = self.num_pre_solved;
    self.num_pre_solved =
      self.num_pre_solved.checked_add(1).expect("pre_solved wire u32");
    if self.has_witness() {
      self.pre_solved_vals.push(val());
    }
    if self.record_constraints() {
      let gate_idx =
        u32::try_from(self.pre_gates.len()).expect("pre_gates fit u32");
      let g = make_gate(self);
      self.pre_gates.push(g);
      self.pre_hints.push(RawPreHint::Solve { gate: gate_idx });
    }
    Wire::PreSolved(idx)
  }

  /// Push a pre-commitment check gate (no new solved wire).
  fn push_check_gate(&mut self, g: RawGate) {
    if self.record_constraints() {
      self.pre_gates.push(g);
    }
  }

  /// Check `expr == 0` in witness mode and record first error if violated.
  #[inline]
  fn assert_zero_witness(&mut self, residual: Fr, ctx: &'static str) {
    if self.has_witness() && !residual.is_zero() {
      self.record_error(format!("unsatisfied PLONK gate ({ctx})"));
    }
  }

  /// Allocate a range-checked chunk in `[0, 1 << logup_bits)` backed by the
  /// primary BSB22 LogUp lookup table.
  pub fn alloc_chunk(&mut self, val: impl FnOnce() -> u64) -> Wire {
    let mut v_u64 = 0u64;
    let w = self.alloc_input(|| {
      v_u64 = val();
      Fr::from(v_u64)
    });
    let Wire::Input(in_idx) = w else { unreachable!() };
    if self.record_constraints() {
      self.range_queries.push(in_idx);
    }
    if self.has_witness() {
      match usize::try_from(v_u64) {
        Ok(idx) if idx < self.table_size => {
          self.table_mults[idx] += 1;
        },
        _ => {
          self.record_error(format!(
            "LogUp range-check chunk {v_u64} exceeds table size {}",
            self.table_size
          ));
        },
      }
    }
    w
  }

  /// Allocate a range-checked `u16` (`< 2^16`) when `logup_bits == 16`.
  #[inline]
  pub fn alloc_u16(&mut self, val: impl FnOnce() -> u16) -> Wire {
    debug_assert_eq!(self.logup_bits, 16);
    self.alloc_chunk(|| u64::from(val()))
  }

  /// Allocate a range-checked `u8` (`< 256`) backed by the quadratic-pole
  /// tagged `u8` BSB22 LogUp table (`1 / (gamma^2 + gamma + h)`).
  ///
  /// Soundness: over `Fr(X)`, the denominator `X^2 + X + h` is monic quadratic
  /// whose roots sum to `-1`; hence `X^2 + X + h = (X + a)(X + b)` with
  /// `a, b ∈ [0, 65536)` forces `a + b = 1` over `Z`, i.e., `h = 0 ∈ [0, 256)`.
  /// Thus any `h ∉ [0, 256)` creates an uncancellable pole.
  pub fn alloc_u8(&mut self, val: impl FnOnce() -> u8) -> Wire {
    let mut v_u8 = 0u8;
    let w = self.alloc_input(|| {
      v_u8 = val();
      Fr::from(u64::from(v_u8))
    });
    let Wire::Input(in_idx) = w else { unreachable!() };
    if self.record_constraints() {
      self.u8_queries.push(in_idx);
    }
    if self.has_witness() {
      self.u8_mults[usize::from(v_u8)] += 1;
    }
    w
  }

  /// Allocate a value constrained strictly to `[0, bound)` with
  /// `1 <= bound <= table_size`, using 1 LogUp lookup when `bound == table_size`
  /// or `bound == 256`, and 2 LogUp lookups otherwise.
  pub fn alloc_bounded_chunk(
    &mut self,
    bound: u64,
    val: impl FnOnce() -> u64,
  ) -> Wire {
    let t = u64::try_from(self.table_size).expect("table fits u64");
    assert!(bound >= 1 && bound <= t, "invalid chunk bound {bound} > {t}");
    if bound == t {
      return self.alloc_chunk(val);
    }
    if bound == 256 {
      let mut raw = 0u64;
      let w = self.alloc_u8(|| {
        raw = val();
        (raw & 0xff) as u8
      });
      if self.has_witness() && raw >= 256 {
        self.record_error(format!("bounded u8 chunk {raw} >= 256"));
      }
      return w;
    }
    let mut v = 0u64;
    let x = self.alloc_chunk(|| {
      v = val();
      v
    });
    let shift = t - bound;
    let y = self.alloc_chunk(|| v.saturating_add(shift));
    let c1 = self.intern_coeff(Fr::ONE);
    let cm1 = self.intern_coeff(-Fr::ONE);
    let c_neg_shift = self.intern_coeff(-Fr::from(shift));
    if self.has_witness() {
      let xv = self.value(x).unwrap();
      let yv = self.value(y).unwrap();
      if v >= bound {
        self.record_error(format!("bounded chunk {v} >= {bound}"));
      }
      self.assert_zero_witness(
        yv - xv - Fr::from(shift),
        "alloc_bounded_chunk shift",
      );
    }
    self.push_check_gate(RawGate {
      a: y,
      b: x,
      c: self.w_one,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: c1,
      beta_id: cm1,
      omega_id: c_neg_shift,
      qc: 0,
    });
    x
  }

  /// Allocate a boolean `Input` wire (`b * (b - 1) = 0`).
  pub fn alloc_bool(&mut self, val: impl FnOnce() -> bool) -> Wire {
    let w = self.alloc_input(|| if val() { Fr::ONE } else { Fr::ZERO });
    self.enforce_bool(w);
    w
  }

  /// Enforce `w * (w - 1) = 0` in 1 PLONK gate.
  pub fn enforce_bool(&mut self, w: Wire) {
    if self.has_witness() {
      let v = self.value(w).unwrap();
      self.assert_zero_witness(v * v - v, "enforce_bool");
    }
    let c1 = self.intern_coeff(Fr::ONE);
    let cm1 = self.intern_coeff(-Fr::ONE);
    self.push_check_gate(RawGate {
      a: w,
      b: w,
      c: w,
      sel: SEL_M | SEL_O,
      alpha_id: c1,
      beta_id: c1,
      omega_id: cm1,
      qc: 0,
    });
  }

  /// Compute `a XOR b = a + b - 2*a*b` on boolean wires in **1 single PLONK gate**
  /// (`-2*a - 2*b + 4*a*b + 2*out = 0`).
  pub fn xor_bit(&mut self, a: Wire, b: Wire) -> Wire {
    let av = self.value(a);
    let bv = self.value(b);
    let out_wire = Wire::PreSolved(self.num_pre_solved);
    let c_neg2 = self.intern_coeff(-Fr::from(2u64));
    let c_pos2 = self.intern_coeff(Fr::from(2u64));
    self.alloc_pre_solved_with_gate(
      |_| RawGate {
        a,
        b,
        c: out_wire,
        sel: SEL_L | SEL_R | SEL_O | SEL_M,
        alpha_id: c_neg2,
        beta_id: c_neg2,
        omega_id: c_pos2,
        qc: 0,
      },
      || {
        let x = av.unwrap();
        let y = bv.unwrap();
        x + y - Fr::from(2u64) * x * y
      },
    )
  }

  /// Compute `1 - b` for a wire `b` in 1 gate (`b + out - 1 = 0`).
  pub fn not_bit(&mut self, b: Wire) -> Wire {
    let bv = self.value(b);
    let out_wire = Wire::PreSolved(self.num_pre_solved);
    let w_zero = self.w_zero;
    let c1 = self.intern_coeff(Fr::ONE);
    self.alloc_pre_solved_with_gate(
      |_| RawGate {
        a: b,
        b: w_zero,
        c: out_wire,
        sel: SEL_L | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: c1,
        qc: -1,
      },
      || Fr::ONE - bv.unwrap(),
    )
  }

  /// Compute `a * b` in 1 PLONK gate (`a * b - out = 0`).
  pub fn mul(&mut self, a: Wire, b: Wire) -> Wire {
    let av = self.value(a);
    let bv = self.value(b);
    let out_wire = Wire::PreSolved(self.num_pre_solved);
    let c1 = self.intern_coeff(Fr::ONE);
    let cm1 = self.intern_coeff(-Fr::ONE);
    self.alloc_pre_solved_with_gate(
      |_| RawGate {
        a,
        b,
        c: out_wire,
        sel: SEL_M | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: cm1,
        qc: 0,
      },
      || av.unwrap() * bv.unwrap(),
    )
  }

  /// Compute `a + b` in 1 gate.
  #[inline]
  pub fn add(&mut self, a: Wire, b: Wire) -> Wire {
    self.lin_comb(&[(a, Fr::ONE), (b, Fr::ONE)], Fr::ZERO)
  }

  /// Compute `a - b` in 1 gate.
  #[inline]
  pub fn sub(&mut self, a: Wire, b: Wire) -> Wire {
    self.lin_comb(&[(a, Fr::ONE), (b, -Fr::ONE)], Fr::ZERO)
  }

  /// Compute `c * a` in 1 gate (or 0 gates if `c == 0` or `c == 1`).
  #[inline]
  pub fn scale(&mut self, c: Fr, a: Wire) -> Wire {
    self.lin_comb(&[(a, c)], Fr::ZERO)
  }

  /// Compute a constant wire `val` (0 gates for 0 or 1; 1 gate otherwise).
  pub fn constant(&mut self, val: Fr) -> Wire {
    if val.is_zero() {
      return self.w_zero;
    }
    if val == Fr::ONE {
      return self.w_one;
    }
    self.lin_comb(&[], val)
  }

  /// Compute `const_offset + Σ coeff_i * wire_i` cleanly in at most `max(k-1, 1)`
  /// gates (0 gates if constant 0/1 or single wire with coeff 1 and offset 0).
  pub fn lin_comb(&mut self, terms: &[(Wire, Fr)], const_offset: Fr) -> Wire {
    let mut k = const_offset;
    let mut active: Vec<(Wire, Fr)> = Vec::with_capacity(terms.len() + 1);
    for &(w, c) in terms {
      if c.is_zero() || w == self.w_zero {
        continue;
      }
      if w == self.w_one {
        k += c;
        continue;
      }
      if let Some((_, existing)) = active.iter_mut().find(|(ew, _)| *ew == w) {
        *existing += c;
      } else {
        active.push((w, c));
      }
    }
    active.retain(|(_, c)| !c.is_zero());

    if !k.is_zero() {
      active.push((self.w_one, k));
    }

    if active.is_empty() {
      return self.w_zero;
    }
    if active.len() == 1 && active[0].1 == Fr::ONE {
      return active[0].0;
    }
    if active.len() == 1 {
      let (w, c) = active[0];
      let wv = self.value(w);
      let out_wire = Wire::PreSolved(self.num_pre_solved);
      let w_zero = self.w_zero;
      let cc = self.intern_coeff(c);
      let c1 = self.intern_coeff(Fr::ONE);
      let cm1 = self.intern_coeff(-Fr::ONE);
      return self.alloc_pre_solved_with_gate(
        |_| RawGate {
          a: w,
          b: w_zero,
          c: out_wire,
          sel: SEL_L | SEL_O,
          alpha_id: cc,
          beta_id: c1,
          omega_id: cm1,
          qc: 0,
        },
        || c * wv.unwrap(),
      );
    }

    let (w0, c0) = active[0];
    let (w1, c1_fr) = active[1];
    let mut acc = {
      let v0 = self.value(w0);
      let v1 = self.value(w1);
      let out_wire = Wire::PreSolved(self.num_pre_solved);
      let id0 = self.intern_coeff(c0);
      let id1 = self.intern_coeff(c1_fr);
      let cm1 = self.intern_coeff(-Fr::ONE);
      self.alloc_pre_solved_with_gate(
        |_| RawGate {
          a: w0,
          b: w1,
          c: out_wire,
          sel: SEL_L | SEL_R | SEL_O,
          alpha_id: id0,
          beta_id: id1,
          omega_id: cm1,
          qc: 0,
        },
        || c0 * v0.unwrap() + c1_fr * v1.unwrap(),
      )
    };

    let id_one = self.intern_coeff(Fr::ONE);
    let id_neg1 = self.intern_coeff(-Fr::ONE);
    for &(wi, ci) in &active[2..] {
      let vacc = self.value(acc);
      let vi = self.value(wi);
      let out_wire = Wire::PreSolved(self.num_pre_solved);
      let id_ci = self.intern_coeff(ci);
      acc = self.alloc_pre_solved_with_gate(
        |_| RawGate {
          a: acc,
          b: wi,
          c: out_wire,
          sel: SEL_L | SEL_R | SEL_O,
          alpha_id: id_one,
          beta_id: id_ci,
          omega_id: id_neg1,
          qc: 0,
        },
        || vacc.unwrap() + ci * vi.unwrap(),
      );
    }
    acc
  }

  /// Enforce `const_offset + Σ coeff_i * wire_i == 0` in at most `max(k-2, 1)`
  /// gates.
  pub fn enforce_lin_zero(
    &mut self,
    terms: &[(Wire, Fr)],
    const_offset: Fr,
    ctx: &'static str,
  ) {
    let mut k = const_offset;
    let mut active: Vec<(Wire, Fr)> = Vec::with_capacity(terms.len() + 1);
    for &(w, c) in terms {
      if c.is_zero() || w == self.w_zero {
        continue;
      }
      if w == self.w_one {
        k += c;
        continue;
      }
      if let Some((_, existing)) = active.iter_mut().find(|(ew, _)| *ew == w) {
        *existing += c;
      } else {
        active.push((w, c));
      }
    }
    active.retain(|(_, c)| !c.is_zero());
    if !k.is_zero() {
      active.push((self.w_one, k));
    }

    if self.has_witness() {
      let mut sum = Fr::ZERO;
      for &(w, c) in &active {
        sum += c * self.value(w).unwrap();
      }
      self.assert_zero_witness(sum, ctx);
    }

    if active.is_empty() {
      return;
    }
    if active.len() == 1 {
      let (w0, c0) = active[0];
      let id0 = self.intern_coeff(c0);
      let c1 = self.intern_coeff(Fr::ONE);
      self.push_check_gate(RawGate {
        a: w0,
        b: self.w_zero,
        c: self.w_zero,
        sel: SEL_L,
        alpha_id: id0,
        beta_id: c1,
        omega_id: c1,
        qc: 0,
      });
      return;
    }
    if active.len() == 2 {
      let (w0, c0) = active[0];
      let (w1, c1_fr) = active[1];
      let id0 = self.intern_coeff(c0);
      let id1 = self.intern_coeff(c1_fr);
      let c1 = self.intern_coeff(Fr::ONE);
      self.push_check_gate(RawGate {
        a: w0,
        b: w1,
        c: self.w_zero,
        sel: SEL_L | SEL_R,
        alpha_id: id0,
        beta_id: id1,
        omega_id: c1,
        qc: 0,
      });
      return;
    }

    let head_len = active.len() - 2;
    let acc = self.lin_comb(&active[..head_len], Fr::ZERO);
    let (wa, ca) = active[head_len];
    let (wb, cb) = active[head_len + 1];
    let id1 = self.intern_coeff(Fr::ONE);
    let ida = self.intern_coeff(ca);
    let idb = self.intern_coeff(cb);
    self.push_check_gate(RawGate {
      a: acc,
      b: wa,
      c: wb,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: id1,
      beta_id: ida,
      omega_id: idb,
      qc: 0,
    });
  }

  /// Enforce `a == b` in 1 gate.
  pub fn enforce_eq(&mut self, a: Wire, b: Wire, ctx: &'static str) {
    self.enforce_lin_zero(&[(a, Fr::ONE), (b, -Fr::ONE)], Fr::ZERO, ctx);
  }

  /// Enforce `a * b == c` in 1 gate.
  pub fn enforce_mul(&mut self, a: Wire, b: Wire, c: Wire, ctx: &'static str) {
    if self.has_witness() {
      let av = self.value(a).unwrap();
      let bv = self.value(b).unwrap();
      let cv = self.value(c).unwrap();
      self.assert_zero_witness(av * bv - cv, ctx);
    }
    let c1 = self.intern_coeff(Fr::ONE);
    let cm1 = self.intern_coeff(-Fr::ONE);
    self.push_check_gate(RawGate {
      a,
      b,
      c,
      sel: SEL_M | SEL_O,
      alpha_id: c1,
      beta_id: c1,
      omega_id: cm1,
      qc: 0,
    });
  }

  /// Enforce `w != 0` via an inverse witness (`w * inv = 1`).
  pub fn enforce_nonzero(&mut self, w: Wire, ctx: &'static str) {
    let wv = self.value(w);
    let inv = self.alloc_input(|| {
      let x = wv.unwrap();
      x.inverse().unwrap_or(Fr::ZERO)
    });
    if self.has_witness() && wv.unwrap().is_zero() {
      self.record_error(format!("enforce_nonzero failed on zero wire ({ctx})"));
    }
    self.enforce_mul(w, inv, self.w_one, ctx);
  }

  /// Multiplexer: returns `if cond == 1 { when_true } else { when_false }`.
  pub fn select(
    &mut self,
    cond: Wire,
    when_false: Wire,
    when_true: Wire,
  ) -> Wire {
    let diff = self.sub(when_true, when_false);
    let prod = self.mul(cond, diff);
    self.add(when_false, prod)
  }

  /// Allocate `n_bits` little-endian boolean wires and return `(bits, packed)`.
  pub fn alloc_bits_le(
    &mut self,
    n_bits: usize,
    val_bits: impl FnOnce() -> Vec<bool>,
  ) -> (Vec<Wire>, Wire) {
    assert!(n_bits <= 254, "n_bits {n_bits} exceeds BLS12-381 Fr capacity");
    let bit_vals = if self.has_witness() {
      let v = val_bits();
      assert_eq!(v.len(), n_bits);
      v
    } else {
      vec![false; n_bits]
    };
    let mut bits = Vec::with_capacity(n_bits);
    let mut terms = Vec::with_capacity(n_bits);
    let mut pow2 = Fr::ONE;
    for b_val in bit_vals {
      let b = self.alloc_bool(|| b_val);
      bits.push(b);
      terms.push((b, pow2));
      pow2 = pow2.double();
    }
    let packed = self.lin_comb(&terms, Fr::ZERO);
    (bits, packed)
  }

  /// Pack existing boolean wires `bits_le` (little-endian, `<= 254` bits) into one `Fr`.
  pub fn pack_bits_le(&mut self, bits_le: &[Wire]) -> Wire {
    assert!(bits_le.len() <= 254);
    let mut terms = Vec::with_capacity(bits_le.len());
    let mut pow2 = Fr::ONE;
    for &b in bits_le {
      terms.push((b, pow2));
      pow2 = pow2.double();
    }
    self.lin_comb(&terms, Fr::ZERO)
  }

  /// Finish in `WitnessOnly` mode and return the exact `Input` wire vector
  /// (`0..scs.cells`) ready for [`super::super::prove`].
  pub fn finish_witness(mut self) -> Result<Vec<Fr>, String> {
    assert!(
      self.has_witness(),
      "finish_witness called on ConstraintsOnly builder"
    );
    if let Some(err) = self.first_error.take() {
      return Err(err);
    }
    self.input_vals.reserve(self.table_size + U8_TABLE_SIZE);
    for &m in &self.table_mults {
      self.input_vals.push(Fr::from(m));
    }
    for &m in &self.u8_mults {
      self.input_vals.push(Fr::from(m));
    }
    Ok(self.input_vals)
  }

  /// Finish in `ConstraintsOnly` mode and return the validated [`ScsFile<Bls12381>`]
  /// together with its canonical encoded `ix-aiur-scs-v1` bytes.
  pub fn finish_scs(self) -> Result<(ScsFile<Bls12381>, Vec<u8>), String> {
    assert!(
      self.record_constraints(),
      "finish_scs called on WitnessOnly builder"
    );
    let (scs, bytes, _) = self.finish_internal(false)?;
    Ok((scs, bytes))
  }

  /// Finish in `Both` mode and return `(ScsFile, scs_bytes, input_wires)`.
  pub fn finish_both(
    self,
  ) -> Result<(ScsFile<Bls12381>, Vec<u8>, Vec<Fr>), String> {
    assert_eq!(self.mode, BuilderMode::Both);
    let (scs, bytes, wit) = self.finish_internal(true)?;
    Ok((scs, bytes, wit.expect("witness present in Both mode")))
  }

  fn finish_internal(
    mut self,
    want_witness: bool,
  ) -> Result<(ScsFile<Bls12381>, Vec<u8>, Option<Vec<Fr>>), String> {
    if want_witness && let Some(err) = self.first_error.take() {
      return Err(err);
    }

    // 1. Append primary table multiplicities + u8 table multiplicities at the
    //    end of the contiguous `Input` prefix `0..cells`.
    let mult_base = self.num_inputs;
    let table_u32 = u32::try_from(self.table_size).expect("table fits u32");
    let u8_mult_base =
      mult_base.checked_add(table_u32).expect("u8 base fits u32");
    let u8_table_u32 = u32::try_from(U8_TABLE_SIZE).expect("u8 table fits u32");
    self.num_inputs =
      u8_mult_base.checked_add(u8_table_u32).expect("cells fit u32");
    let cells = self.num_inputs as usize;

    let witness_out = if want_witness {
      self.input_vals.reserve(self.table_size + U8_TABLE_SIZE);
      for &m in &self.table_mults {
        self.input_vals.push(Fr::from(m));
      }
      for &m in &self.u8_mults {
        self.input_vals.push(Fr::from(m));
      }
      debug_assert_eq!(self.input_vals.len(), cells);
      Some(std::mem::take(&mut self.input_vals))
    } else {
      None
    };

    // 2. Remap logical wires: Input(i) -> i, PreSolved(k) -> cells + k.
    let cells_u32 = self.num_inputs;
    let remap = |w: Wire| -> u32 {
      match w {
        Wire::Input(i) => i,
        Wire::PreSolved(k) => cells_u32 + k,
      }
    };
    let w_one_id = remap(self.w_one);
    let w_zero_id = remap(self.w_zero);

    let pre = self.pre_gates.len();
    let total_queries = self.range_queries.len() + self.u8_queries.len();
    let total_table = self.table_size + U8_TABLE_SIZE;
    let mut gates: Vec<PackedGate> =
      Vec::with_capacity(pre + 3 * total_queries + 2 * total_table + 8);
    for rg in &self.pre_gates {
      gates.push(PackedGate {
        a: remap(rg.a),
        b: remap(rg.b),
        c: remap(rg.c),
        sel: rg.sel,
        alpha_id: rg.alpha_id,
        beta_id: rg.beta_id,
        omega_id: rg.omega_id,
        qc: rg.qc,
      });
    }

    let mut hints: Vec<WireHint> = Vec::with_capacity(
      cells + self.pre_hints.len() + 3 * total_queries + 2 * total_table + 8,
    );
    hints.resize(cells, WireHint::Input);
    for h in &self.pre_hints {
      let RawPreHint::Solve { gate } = *h;
      hints.push(WireHint::Solve { gate });
    }

    // 3. BSB22 committed wires: all primary queries, all u8 queries, all primary
    //    table multiplicities, all u8 table multiplicities.
    let mut commits: Vec<u32> = Vec::with_capacity(total_queries + total_table);
    commits.extend_from_slice(&self.range_queries);
    commits.extend_from_slice(&self.u8_queries);
    for t in 0..table_u32 {
      commits.push(mult_base + t);
    }
    for t in 0..u8_table_u32 {
      commits.push(u8_mult_base + t);
    }

    // 4. BSB22 Fiat-Shamir challenge wire `gamma` + quadratic-pole shift
    //    `gamma_u8 = gamma^2 + gamma` (2 gates total!).
    let w_gamma = u32::try_from(hints.len()).expect("gamma wire fits u32");
    hints.push(WireHint::Challenge);

    let c1 = self.intern_coeff(Fr::ONE);
    let cm1 = self.intern_coeff(-Fr::ONE);

    // w_gamma_u8 = gamma^2 + gamma  =>  1*gamma + 1*gamma*gamma - w_gamma_u8 = 0 (1 gate!).
    let g_gu8 = u32::try_from(gates.len()).expect("gate fits u32");
    let w_gamma_u8 = u32::try_from(hints.len()).expect("wire fits u32");
    hints.push(WireHint::Solve { gate: g_gu8 });
    gates.push(PackedGate {
      a: w_gamma,
      b: w_gamma,
      c: w_gamma_u8,
      sel: SEL_L | SEL_M | SEL_O,
      alpha_id: c1,
      beta_id: c1,
      omega_id: cm1,
      qc: 0,
    });

    // 5. Post-commitment LogUp running sum:
    //      Σ_{v in primary} 1/(gamma + v) + Σ_{h in u8} 1/(gamma_u8 + h)
    //      - Σ_{t < T} m_t/(gamma + t) - Σ_{t < 256} m_u8_t/(gamma_u8 + t) == 0.
    //    Table entries use 1-gate `t*qt + qt*base - m_t = 0` (`alpha = t, beta = 1/t`),
    //    eliminating 65,790 table denominator gates!
    let mut acc_wire: Option<u32> = None;

    // 5a. Primary table queries.
    for &v_wire in &self.range_queries {
      let g_d = u32::try_from(gates.len()).expect("gate fits u32");
      let w_d = u32::try_from(hints.len()).expect("wire fits u32");
      hints.push(WireHint::Solve { gate: g_d });
      gates.push(PackedGate {
        a: w_gamma,
        b: v_wire,
        c: w_d,
        sel: SEL_L | SEL_R | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: cm1,
        qc: 0,
      });

      let g_q = u32::try_from(gates.len()).expect("gate fits u32");
      let w_q = u32::try_from(hints.len()).expect("wire fits u32");
      hints.push(WireHint::Solve { gate: g_q });
      gates.push(PackedGate {
        a: w_q,
        b: w_d,
        c: w_one_id,
        sel: SEL_M | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: cm1,
        qc: 0,
      });

      match acc_wire {
        None => acc_wire = Some(w_q),
        Some(prev) => {
          let g_s = u32::try_from(gates.len()).expect("gate fits u32");
          let w_s = u32::try_from(hints.len()).expect("wire fits u32");
          hints.push(WireHint::Solve { gate: g_s });
          gates.push(PackedGate {
            a: prev,
            b: w_q,
            c: w_s,
            sel: SEL_L | SEL_R | SEL_O,
            alpha_id: c1,
            beta_id: c1,
            omega_id: cm1,
            qc: 0,
          });
          acc_wire = Some(w_s);
        },
      }
    }

    // 5b. Tagged `u8` queries (`1 / (gamma_u8 + h)`).
    for &h_wire in &self.u8_queries {
      let g_d = u32::try_from(gates.len()).expect("gate fits u32");
      let w_d = u32::try_from(hints.len()).expect("wire fits u32");
      hints.push(WireHint::Solve { gate: g_d });
      gates.push(PackedGate {
        a: w_gamma_u8,
        b: h_wire,
        c: w_d,
        sel: SEL_L | SEL_R | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: cm1,
        qc: 0,
      });

      let g_q = u32::try_from(gates.len()).expect("gate fits u32");
      let w_q = u32::try_from(hints.len()).expect("wire fits u32");
      hints.push(WireHint::Solve { gate: g_q });
      gates.push(PackedGate {
        a: w_q,
        b: w_d,
        c: w_one_id,
        sel: SEL_M | SEL_O,
        alpha_id: c1,
        beta_id: c1,
        omega_id: cm1,
        qc: 0,
      });

      match acc_wire {
        None => acc_wire = Some(w_q),
        Some(prev) => {
          let g_s = u32::try_from(gates.len()).expect("gate fits u32");
          let w_s = u32::try_from(hints.len()).expect("wire fits u32");
          hints.push(WireHint::Solve { gate: g_s });
          gates.push(PackedGate {
            a: prev,
            b: w_q,
            c: w_s,
            sel: SEL_L | SEL_R | SEL_O,
            alpha_id: c1,
            beta_id: c1,
            omega_id: cm1,
            qc: 0,
          });
          acc_wire = Some(w_s);
        },
      }
    }

    // Precompute batch inverses of `1..=max(table_size, 256)` for 1-gate table
    // quotients `t * qt + 1 * qt * base - m_t = 0` (`alpha = t`, `beta = 1/t`).
    let max_t = self.table_size.max(U8_TABLE_SIZE);
    let mut t_invs: Vec<Fr> = (1..max_t).map(|t| Fr::from(t as u64)).collect();
    super::super::solver::batch_invert_in_place::<Bls12381>(&mut t_invs)?;

    // Helper closure logic inlined for both primary table and u8 table.
    let mut emit_table = |this: &mut Self,
                          base_wire: u32,
                          mult_start: u32,
                          len: u32,
                          is_final_table: bool| {
      for t in 0..len {
        let m_wire = mult_start + t;
        let g_q = u32::try_from(gates.len()).expect("gate fits u32");
        let w_qt = u32::try_from(hints.len()).expect("wire fits u32");
        hints.push(WireHint::Solve { gate: g_q });
        if t == 0 {
          // qt * base_wire - m_0 = 0
          gates.push(PackedGate {
            a: w_qt,
            b: base_wire,
            c: m_wire,
            sel: SEL_M | SEL_O,
            alpha_id: c1,
            beta_id: c1,
            omega_id: cm1,
            qc: 0,
          });
        } else {
          // t * qt + (t * (1/t)) * qt * base_wire - m_t = 0
          let t_fr = Fr::from(u64::from(t));
          let t_inv = t_invs[(t - 1) as usize];
          let al_id = this.intern_coeff(t_fr);
          let be_id = this.intern_coeff(t_inv);
          gates.push(PackedGate {
            a: w_qt,
            b: base_wire,
            c: m_wire,
            sel: SEL_L | SEL_M | SEL_O,
            alpha_id: al_id,
            beta_id: be_id,
            omega_id: cm1,
            qc: 0,
          });
        }

        let is_last = is_final_table && (t + 1 == len);
        match (acc_wire, is_last) {
          (None, false) => {
            let g_s = u32::try_from(gates.len()).expect("gate fits u32");
            let w_s = u32::try_from(hints.len()).expect("wire fits u32");
            hints.push(WireHint::Solve { gate: g_s });
            gates.push(PackedGate {
              a: w_qt,
              b: w_zero_id,
              c: w_s,
              sel: SEL_L | SEL_O,
              alpha_id: cm1,
              beta_id: c1,
              omega_id: cm1,
              qc: 0,
            });
            acc_wire = Some(w_s);
          },
          (None, true) => {
            gates.push(PackedGate {
              a: w_qt,
              b: w_zero_id,
              c: w_zero_id,
              sel: SEL_L,
              alpha_id: c1,
              beta_id: c1,
              omega_id: c1,
              qc: 0,
            });
          },
          (Some(prev), false) => {
            let g_s = u32::try_from(gates.len()).expect("gate fits u32");
            let w_s = u32::try_from(hints.len()).expect("wire fits u32");
            hints.push(WireHint::Solve { gate: g_s });
            gates.push(PackedGate {
              a: prev,
              b: w_qt,
              c: w_s,
              sel: SEL_L | SEL_R | SEL_O,
              alpha_id: c1,
              beta_id: cm1,
              omega_id: cm1,
              qc: 0,
            });
            acc_wire = Some(w_s);
          },
          (Some(prev), true) => {
            gates.push(PackedGate {
              a: prev,
              b: w_qt,
              c: w_zero_id,
              sel: SEL_L | SEL_R,
              alpha_id: c1,
              beta_id: cm1,
              omega_id: c1,
              qc: 0,
            });
          },
        }
      }
    };

    emit_table(&mut self, w_gamma, mult_base, table_u32, false);
    emit_table(&mut self, w_gamma_u8, u8_mult_base, u8_table_u32, true);

    let witness_width =
      u32::try_from(cells - self.num_public).expect("witness width fits u32");
    let mut tables = vec![Table {
      name: "root".into(),
      cell_base: 0,
      rows: 1,
      width: u32::try_from(self.num_public).expect("publics fit u32"),
    }];
    if witness_width > 0 {
      tables.push(Table {
        name: "witness".into(),
        cell_base: u64::try_from(self.num_public).expect("fits u64"),
        rows: 1,
        width: witness_width,
      });
    }

    let scs_builder = ScsBuilder::<Bls12381> {
      publics: self.num_public,
      wires: hints.len(),
      pre,
      gamma: w_gamma,
      beta: w_gamma,
      outputs: Vec::new(),
      coeffs: self.coeffs,
      gates,
      commits,
      hints,
      tables,
    };
    let bytes = scs_builder.encode();
    let scs = ScsFile::<Bls12381>::parse(&bytes)?;
    Ok((scs, bytes, witness_out))
  }
}
