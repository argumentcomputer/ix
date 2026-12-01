//! Dual-mode R1CS gadget builder over BN254 `Fr` (`commitments = 0`).
//!
//! A single synthesis function drives three modes with identical wire layout
//! by construction:
//! - [`BuilderMode::ConstraintsOnly`]: builds [`R1cs`] without witness data.
//! - [`BuilderMode::WitnessOnly`]: computes the full wire assignment `Vec<Fr>`
//!   without allocating constraint vectors (and checks every constraint inline).
//! - [`BuilderMode::Both`]: builds [`R1cs`] and `Vec<Fr>` simultaneously,
//!   asserting every constraint as it is emitted.
//!
//! Includes core boolean, bit-decomposition, strict `< M` constant-modulus
//! range checks, canonical BN254 `Fr` big-endian serialization, and FIPS 180-4
//! SHA-256 compression with custom precomputed midstates.

use super::r1cs::{LinearCombination, R1cs};
use ark_bn254::Fr;
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField, Zero};

/// Standard FIPS 180-4 SHA-256 initial hash state `H^(0)`.
pub const SHA256_IV: [u32; 8] = [
  0x6a09_e667,
  0xbb67_ae85,
  0x3c6e_f372,
  0xa54f_f53a,
  0x510e_527f,
  0x9b05_688c,
  0x1f83_d9ab,
  0x5be0_cd19,
];

/// Standard FIPS 180-4 SHA-256 round constants `K[0..64]`.
pub const SHA256_K: [u32; 64] = [
  0x428a_2f98,
  0x7137_4491,
  0xb5c0_fbcf,
  0xe9b5_dba5,
  0x3956_c25b,
  0x59f1_11f1,
  0x923f_82a4,
  0xab1c_5ed5,
  0xd807_aa98,
  0x1283_5b01,
  0x2431_85be,
  0x550c_7dc3,
  0x72be_5d74,
  0x80de_b1fe,
  0x9bdc_06a7,
  0xc19b_f174,
  0xe49b_69c1,
  0xefbe_4786,
  0x0fc1_9dc6,
  0x240c_a1cc,
  0x2de9_2c6f,
  0x4a74_84aa,
  0x5cb0_a9dc,
  0x76f9_88da,
  0x983e_5152,
  0xa831_c66d,
  0xb003_27c8,
  0xbf59_7fc7,
  0xc6e0_0bf3,
  0xd5a7_9147,
  0x06ca_6351,
  0x1429_2967,
  0x27b7_0a85,
  0x2e1b_2138,
  0x4d2c_6dfc,
  0x5338_0d13,
  0x650a_7354,
  0x766a_0abb,
  0x81c2_c92e,
  0x9272_2c85,
  0xa2bf_e8a1,
  0xa81a_664b,
  0xc24b_8b70,
  0xc76c_51a3,
  0xd192_e819,
  0xd699_0624,
  0xf40e_3585,
  0x106a_a070,
  0x19a4_c116,
  0x1e37_6c08,
  0x2748_774c,
  0x34b0_bcb5,
  0x391c_0cb3,
  0x4ed8_aa4a,
  0x5b9c_ca4f,
  0x682e_6ff3,
  0x748f_82ee,
  0x78a5_636f,
  0x84c8_7814,
  0x8cc7_0208,
  0x90be_fffa,
  0xa450_6ceb,
  0xbef9_a3f7,
  0xc671_78f2,
];

/// Execution mode of [`R1csBuilder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuilderMode {
  /// Record R1CS constraints without computing witness values.
  ConstraintsOnly,
  /// Compute witness values (and check constraints inline) without storing
  /// constraint vectors.
  WitnessOnly,
  /// Record R1CS constraints and compute witness values simultaneously.
  Both,
}

/// Linear combination handle tracked by [`R1csBuilder`].
///
/// `const_val` depends strictly on circuit structure (never witness data), so
/// constant folding allocates the exact same wires and constraints across all
/// [`BuilderMode`] variants.
#[derive(Clone, Debug)]
pub struct Lc {
  terms: Vec<(usize, Fr)>,
  const_val: Option<Fr>,
  value: Option<Fr>,
}

impl Lc {
  /// Returns `Some(c)` iff this linear combination is statically a compile-time
  /// constant `c · ONE_WIRE`.
  #[inline]
  pub const fn const_val(&self) -> Option<Fr> {
    self.const_val
  }

  /// Returns the concrete witness value if the builder is in witness mode.
  #[inline]
  pub const fn value(&self) -> Option<Fr> {
    self.value
  }
}

fn coalesce_terms(terms: &mut Vec<(usize, Fr)>) {
  if terms.len() <= 1 {
    if terms.len() == 1 && terms[0].1.is_zero() {
      terms.clear();
    }
    return;
  }
  terms.sort_unstable_by_key(|&(wire, _)| wire);
  let mut write = 0usize;
  for read in 0..terms.len() {
    let (wire, coeff) = terms[read];
    if coeff.is_zero() {
      continue;
    }
    if write > 0 && terms[write - 1].0 == wire {
      terms[write - 1].1 += coeff;
      if terms[write - 1].1.is_zero() {
        write -= 1;
      }
    } else {
      terms[write] = (wire, coeff);
      write += 1;
    }
  }
  terms.truncate(write);
}

/// R1CS constraint and witness builder over BN254 `Fr`.
pub struct R1csBuilder {
  mode: BuilderMode,
  num_public: usize,
  num_wires: usize,
  num_constraints: usize,
  r1cs: Option<R1cs>,
  assignment: Option<Vec<Fr>>,
  first_error: Option<String>,
}

impl R1csBuilder {
  /// Create a new builder with `num_public` public input slots (wires
  /// `1..=num_public`).
  pub fn new(mode: BuilderMode, num_public: usize) -> Self {
    let r1cs = match mode {
      BuilderMode::ConstraintsOnly | BuilderMode::Both => {
        Some(R1cs::new(num_public))
      },
      BuilderMode::WitnessOnly => None,
    };
    let assignment = match mode {
      BuilderMode::WitnessOnly | BuilderMode::Both => {
        let mut vals = Vec::with_capacity(1 + num_public);
        vals.push(Fr::ONE);
        vals.resize(1 + num_public, Fr::ZERO);
        Some(vals)
      },
      BuilderMode::ConstraintsOnly => None,
    };
    Self {
      mode,
      num_public,
      num_wires: 1 + num_public,
      num_constraints: 0,
      r1cs,
      assignment,
      first_error: None,
    }
  }

  /// Create a constraint-only builder.
  pub fn constraints_only(num_public: usize) -> Self {
    Self::new(BuilderMode::ConstraintsOnly, num_public)
  }

  /// Create a witness-only builder.
  pub fn witness_only(num_public: usize) -> Self {
    Self::new(BuilderMode::WitnessOnly, num_public)
  }

  /// Create a dual builder recording both constraints and witness values.
  pub fn both(num_public: usize) -> Self {
    Self::new(BuilderMode::Both, num_public)
  }

  #[inline]
  pub const fn mode(&self) -> BuilderMode {
    self.mode
  }

  #[inline]
  pub const fn record_constraints(&self) -> bool {
    !matches!(self.mode, BuilderMode::WitnessOnly)
  }

  #[inline]
  pub const fn has_witness(&self) -> bool {
    !matches!(self.mode, BuilderMode::ConstraintsOnly)
  }

  #[inline]
  pub const fn num_wires(&self) -> usize {
    self.num_wires
  }

  #[inline]
  pub const fn num_constraints(&self) -> usize {
    self.num_constraints
  }

  /// Pre-reserve capacity for large circuits.
  pub fn reserve(&mut self, wires: usize, constraints: usize) {
    if let Some(r1cs) = &mut self.r1cs {
      r1cs.constraints.reserve(constraints);
    }
    if let Some(vals) = &mut self.assignment {
      vals.reserve(wires);
    }
  }

  /// Record the first synthesis/constraint error encountered in witness mode.
  pub fn record_error(&mut self, msg: impl Into<String>) {
    if self.first_error.is_none() {
      self.first_error = Some(msg.into());
    }
  }

  /// Bind public input `index` (`0..num_public`) and return its [`Lc`].
  pub fn public_input(&mut self, index: usize, value: Option<Fr>) -> Lc {
    assert!(
      index < self.num_public,
      "public input index {index} out of bounds (num_public = {})",
      self.num_public
    );
    let wire = 1 + index;
    let val = if self.has_witness() {
      let v = value.unwrap_or_else(|| {
        self.record_error(format!("missing witness for public input {index}"));
        Fr::ZERO
      });
      if let Some(vals) = &mut self.assignment {
        vals[wire] = v;
      }
      Some(v)
    } else {
      None
    };
    let terms = if self.record_constraints() {
      vec![(wire, Fr::ONE)]
    } else {
      Vec::new()
    };
    Lc { terms, const_val: None, value: val }
  }

  /// Allocate a private witness wire whose value is computed lazily only in
  /// witness-bearing modes.
  pub fn alloc_witness(&mut self, value_fn: impl FnOnce() -> Fr) -> Lc {
    let wire = self.num_wires;
    self.num_wires += 1;
    if let Some(r1cs) = &mut self.r1cs {
      let allocated = r1cs.alloc_private();
      debug_assert_eq!(allocated, wire);
    }
    let val = if self.has_witness() {
      let v = value_fn();
      if let Some(vals) = &mut self.assignment {
        vals.push(v);
      }
      Some(v)
    } else {
      None
    };
    let terms = if self.record_constraints() {
      vec![(wire, Fr::ONE)]
    } else {
      Vec::new()
    };
    Lc { terms, const_val: None, value: val }
  }

  /// Allocate a private witness wire directly from `Option<Fr>`.
  pub fn alloc_opt(&mut self, value: Option<Fr>) -> Lc {
    self.alloc_witness(|| value.unwrap_or(Fr::ZERO))
  }

  /// Allocate a boolean witness wire `b ∈ {0, 1}` with constraint
  /// `b * (1 - b) = 0`.
  pub fn alloc_bool(&mut self, value_fn: impl FnOnce() -> bool) -> Lc {
    let b = self.alloc_witness(|| Fr::from(u64::from(value_fn())));
    self.enforce_bool(&b);
    b
  }

  /// Constant `c · ONE_WIRE`.
  pub fn constant(&self, c: Fr) -> Lc {
    let terms = if self.record_constraints() && !c.is_zero() {
      vec![(R1cs::ONE_WIRE, c)]
    } else {
      Vec::new()
    };
    let value = if self.has_witness() { Some(c) } else { None };
    Lc { terms, const_val: Some(c), value }
  }

  /// Constant `0`.
  pub fn zero(&self) -> Lc {
    self.constant(Fr::ZERO)
  }

  /// Constant `1`.
  pub fn one(&self) -> Lc {
    self.constant(Fr::ONE)
  }

  /// Constant `Fr::from(u64::from(b))`.
  pub fn bool_const(&self, b: bool) -> Lc {
    self.constant(Fr::from(u64::from(b)))
  }

  /// Extract concrete witness value (returns `None` in `ConstraintsOnly`).
  #[inline]
  pub fn val(&self, lc: &Lc) -> Option<Fr> {
    if self.has_witness() {
      Some(lc.value.or(lc.const_val).unwrap_or(Fr::ZERO))
    } else {
      None
    }
  }

  /// Linear addition `a + b` (zero constraints).
  pub fn add(&self, a: &Lc, b: &Lc) -> Lc {
    if a.const_val == Some(Fr::ZERO) {
      return b.clone();
    }
    if b.const_val == Some(Fr::ZERO) {
      return a.clone();
    }
    let const_val = match (a.const_val, b.const_val) {
      (Some(x), Some(y)) => Some(x + y),
      _ => None,
    };
    let value = if self.has_witness() {
      Some(
        a.value.or(a.const_val).unwrap_or(Fr::ZERO)
          + b.value.or(b.const_val).unwrap_or(Fr::ZERO),
      )
    } else {
      None
    };
    let terms = if self.record_constraints() {
      if let Some(c) = const_val {
        if c.is_zero() { Vec::new() } else { vec![(R1cs::ONE_WIRE, c)] }
      } else {
        let mut t = Vec::with_capacity(a.terms.len() + b.terms.len());
        t.extend_from_slice(&a.terms);
        t.extend_from_slice(&b.terms);
        if t.len() > 16 {
          coalesce_terms(&mut t);
        }
        t
      }
    } else {
      Vec::new()
    };
    Lc { terms, const_val, value }
  }

  /// Linear subtraction `a - b` (zero constraints).
  pub fn sub(&self, a: &Lc, b: &Lc) -> Lc {
    if b.const_val == Some(Fr::ZERO) {
      return a.clone();
    }
    let const_val = match (a.const_val, b.const_val) {
      (Some(x), Some(y)) => Some(x - y),
      _ => None,
    };
    let value = if self.has_witness() {
      Some(
        a.value.or(a.const_val).unwrap_or(Fr::ZERO)
          - b.value.or(b.const_val).unwrap_or(Fr::ZERO),
      )
    } else {
      None
    };
    let terms = if self.record_constraints() {
      if let Some(c) = const_val {
        if c.is_zero() { Vec::new() } else { vec![(R1cs::ONE_WIRE, c)] }
      } else {
        let mut t = Vec::with_capacity(a.terms.len() + b.terms.len());
        t.extend_from_slice(&a.terms);
        for &(w, c) in &b.terms {
          t.push((w, -c));
        }
        if t.len() > 16 {
          coalesce_terms(&mut t);
        }
        t
      }
    } else {
      Vec::new()
    };
    Lc { terms, const_val, value }
  }

  /// Negation `-a` (zero constraints).
  pub fn neg(&self, a: &Lc) -> Lc {
    self.scale(a, -Fr::ONE)
  }

  /// Scalar multiplication `coeff · a` (zero constraints).
  pub fn scale(&self, a: &Lc, coeff: Fr) -> Lc {
    if coeff.is_zero() {
      return self.zero();
    }
    if coeff == Fr::ONE {
      return a.clone();
    }
    let const_val = a.const_val.map(|x| x * coeff);
    let value = if self.has_witness() {
      Some(a.value.or(a.const_val).unwrap_or(Fr::ZERO) * coeff)
    } else {
      None
    };
    let terms = if self.record_constraints() {
      a.terms.iter().map(|&(w, c)| (w, c * coeff)).collect()
    } else {
      Vec::new()
    };
    Lc { terms, const_val, value }
  }

  /// Linear combination `a + coeff · b` (zero constraints).
  pub fn add_scaled(&self, a: &Lc, b: &Lc, coeff: Fr) -> Lc {
    if coeff.is_zero() {
      return a.clone();
    }
    let sb = self.scale(b, coeff);
    self.add(a, &sb)
  }

  /// Sum a slice of weighted linear combinations `Σ coeff_i · lc_i` (zero
  /// constraints).
  pub fn linear_comb(&self, items: &[(&Lc, Fr)]) -> Lc {
    let mut all_const = true;
    let mut const_acc = Fr::ZERO;
    let mut val_acc = Fr::ZERO;
    let mut total_terms = 0usize;
    for &(lc, coeff) in items {
      if coeff.is_zero() {
        continue;
      }
      if let Some(c) = lc.const_val {
        const_acc += c * coeff;
      } else {
        all_const = false;
      }
      if self.has_witness() {
        val_acc += lc.value.or(lc.const_val).unwrap_or(Fr::ZERO) * coeff;
      }
      total_terms += lc.terms.len();
    }
    if all_const {
      return self.constant(const_acc);
    }
    let terms = if self.record_constraints() {
      let mut t = Vec::with_capacity(total_terms);
      for &(lc, coeff) in items {
        if coeff.is_zero() {
          continue;
        }
        for &(w, c) in &lc.terms {
          t.push((w, c * coeff));
        }
      }
      coalesce_terms(&mut t);
      t
    } else {
      Vec::new()
    };
    let value = if self.has_witness() { Some(val_acc) } else { None };
    Lc { terms, const_val: None, value }
  }

  /// Enforce the R1CS constraint `(a) * (b) = (c)`.
  pub fn enforce(&mut self, a: &Lc, b: &Lc, c: &Lc) {
    let idx = self.num_constraints;
    self.num_constraints += 1;
    if self.has_witness() {
      let av = a.value.or(a.const_val).unwrap_or(Fr::ZERO);
      let bv = b.value.or(b.const_val).unwrap_or(Fr::ZERO);
      let cv = c.value.or(c.const_val).unwrap_or(Fr::ZERO);
      if av * bv != cv {
        self.record_error(format!(
          "R1CS constraint {idx} unsatisfied: ({av}) * ({bv}) != ({cv})"
        ));
      }
    }
    if let Some(r1cs) = &mut self.r1cs {
      r1cs.add_constraint(
        LinearCombination::from_terms(a.terms.clone()),
        LinearCombination::from_terms(b.terms.clone()),
        LinearCombination::from_terms(c.terms.clone()),
      );
    }
  }

  /// Enforce `a == 0`.
  pub fn enforce_zero(&mut self, a: &Lc) {
    let one = self.one();
    let zero = self.zero();
    self.enforce(a, &one, &zero);
  }

  /// Enforce `a == b`.
  pub fn enforce_eq(&mut self, a: &Lc, b: &Lc) {
    let diff = self.sub(a, b);
    self.enforce_zero(&diff);
  }

  /// Enforce `b ∈ {0, 1}` via `b * (1 - b) = 0`.
  pub fn enforce_bool(&mut self, b: &Lc) {
    if let Some(c) = b.const_val {
      if c != Fr::ZERO && c != Fr::ONE {
        self.record_error(format!("constant {c} is not boolean"));
      }
      return;
    }
    let one = self.one();
    let one_minus_b = self.sub(&one, b);
    let zero = self.zero();
    self.enforce(b, &one_minus_b, &zero);
  }

  /// Enforce `a != 0` by allocating `a_inv` and checking `a * a_inv = 1`.
  pub fn enforce_nonzero(&mut self, a: &Lc) -> Lc {
    let inv = self.alloc_witness(|| {
      let v = a.value.or(a.const_val).unwrap_or(Fr::ZERO);
      v.inverse().unwrap_or(Fr::ZERO)
    });
    let one = self.one();
    self.enforce(a, &inv, &one);
    inv
  }

  /// Multiply two linear combinations `a * b` (0 constraints if either is
  /// statically constant, else 1 constraint).
  pub fn mul(&mut self, a: &Lc, b: &Lc) -> Lc {
    if let Some(ca) = a.const_val {
      return self.scale(b, ca);
    }
    if let Some(cb) = b.const_val {
      return self.scale(a, cb);
    }
    let av = self.val(a);
    let bv = self.val(b);
    let out =
      self.alloc_witness(|| av.unwrap_or(Fr::ZERO) * bv.unwrap_or(Fr::ZERO));
    self.enforce(a, b, &out);
    out
  }

  /// Square `a * a` (0 constraints if constant, else 1 constraint).
  pub fn square(&mut self, a: &Lc) -> Lc {
    self.mul(a, a)
  }

  /// Compute `a^{-1}` in `Fr` (enforces `a != 0`).
  pub fn inv(&mut self, a: &Lc) -> Lc {
    if let Some(c) = a.const_val {
      let inv_c = match c.inverse() {
        Some(v) => v,
        None => {
          self.record_error("inversion of constant zero in Fr");
          Fr::ZERO
        },
      };
      return self.constant(inv_c);
    }
    self.enforce_nonzero(a)
  }

  /// Boolean NOT `1 - b` (0 constraints).
  pub fn not(&self, b: &Lc) -> Lc {
    let one = self.one();
    self.sub(&one, b)
  }

  /// Boolean AND `a * b`.
  pub fn and(&mut self, a: &Lc, b: &Lc) -> Lc {
    self.mul(a, b)
  }

  /// Boolean XOR `a + b - 2*a*b` (0 constraints if either constant, else 1).
  pub fn xor2(&mut self, a: &Lc, b: &Lc) -> Lc {
    if let Some(ca) = a.const_val {
      return if ca.is_zero() { b.clone() } else { self.not(b) };
    }
    if let Some(cb) = b.const_val {
      return if cb.is_zero() { a.clone() } else { self.not(a) };
    }
    let ab = self.mul(a, b);
    let sum = self.add(a, b);
    let two_ab = self.scale(&ab, Fr::from(2u64));
    self.sub(&sum, &two_ab)
  }

  /// 3-input boolean XOR `a ^ b ^ c` using the Bellman carry trick:
  /// `carry ∈ {0, 1}`, `out = a + b + c - 2*carry ∈ {0, 1}` (2 constraints,
  /// 1 witness wire; drops to `xor2` if any input is constant).
  pub fn xor3(&mut self, a: &Lc, b: &Lc, c: &Lc) -> Lc {
    if let Some(ca) = a.const_val {
      let bc = self.xor2(b, c);
      return if ca.is_zero() { bc } else { self.not(&bc) };
    }
    if let Some(cb) = b.const_val {
      let ac = self.xor2(a, c);
      return if cb.is_zero() { ac } else { self.not(&ac) };
    }
    if let Some(cc) = c.const_val {
      let ab = self.xor2(a, b);
      return if cc.is_zero() { ab } else { self.not(&ab) };
    }
    let av = self.val(a);
    let bv = self.val(b);
    let cv = self.val(c);
    let carry = self.alloc_bool(|| {
      let s = usize::from(av.unwrap_or(Fr::ZERO) == Fr::ONE)
        + usize::from(bv.unwrap_or(Fr::ZERO) == Fr::ONE)
        + usize::from(cv.unwrap_or(Fr::ZERO) == Fr::ONE);
      s >= 2
    });
    let sum = self.linear_comb(&[
      (a, Fr::ONE),
      (b, Fr::ONE),
      (c, Fr::ONE),
      (&carry, -Fr::from(2u64)),
    ]);
    self.enforce_bool(&sum);
    sum
  }

  /// SHA-256 `Ch(e, f, g) = (e & f) ^ (!e & g) = e*(f - g) + g` (1 constraint).
  pub fn ch_bit(&mut self, e: &Lc, f: &Lc, g: &Lc) -> Lc {
    self.select(e, f, g)
  }

  /// SHA-256 `Maj(a, b, c)`: `maj ∈ {0, 1}`, `a + b + c - 2*maj ∈ {0, 1}`
  /// (2 constraints, 1 witness wire).
  pub fn maj_bit(&mut self, a: &Lc, b: &Lc, c: &Lc) -> Lc {
    if let Some(ca) = a.const_val {
      return if ca.is_zero() { self.and(b, c) } else { self.or(b, c) };
    }
    if let Some(cb) = b.const_val {
      return if cb.is_zero() { self.and(a, c) } else { self.or(a, c) };
    }
    if let Some(cc) = c.const_val {
      return if cc.is_zero() { self.and(a, b) } else { self.or(a, b) };
    }
    let av = self.val(a);
    let bv = self.val(b);
    let cv = self.val(c);
    let maj = self.alloc_bool(|| {
      let s = usize::from(av.unwrap_or(Fr::ZERO) == Fr::ONE)
        + usize::from(bv.unwrap_or(Fr::ZERO) == Fr::ONE)
        + usize::from(cv.unwrap_or(Fr::ZERO) == Fr::ONE);
      s >= 2
    });
    let par = self.linear_comb(&[
      (a, Fr::ONE),
      (b, Fr::ONE),
      (c, Fr::ONE),
      (&maj, -Fr::from(2u64)),
    ]);
    self.enforce_bool(&par);
    maj
  }

  /// Boolean OR `a + b - a*b` (0 constraints if either constant, else 1).
  pub fn or(&mut self, a: &Lc, b: &Lc) -> Lc {
    if let Some(ca) = a.const_val {
      return if ca.is_zero() { b.clone() } else { self.one() };
    }
    if let Some(cb) = b.const_val {
      return if cb.is_zero() { a.clone() } else { self.one() };
    }
    let ab = self.mul(a, b);
    let sum = self.add(a, b);
    self.sub(&sum, &ab)
  }

  /// Conditional select: returns `if_true` when `cond == 1`, `if_false` when
  /// `cond == 0` (`cond * (if_true - if_false) = out - if_false`, 1 constraint).
  pub fn select(&mut self, cond: &Lc, if_true: &Lc, if_false: &Lc) -> Lc {
    if let Some(cc) = cond.const_val {
      return if cc.is_zero() { if_false.clone() } else { if_true.clone() };
    }
    let diff = self.sub(if_true, if_false);
    if diff.const_val == Some(Fr::ZERO) {
      return if_false.clone();
    }
    let prod = self.mul(cond, &diff);
    self.add(&prod, if_false)
  }

  /// Returns a boolean `z ∈ {0, 1}` with `z == 1 ⇔ x == 0` (2 constraints).
  pub fn is_zero(&mut self, x: &Lc) -> Lc {
    if let Some(cx) = x.const_val {
      return self.bool_const(cx.is_zero());
    }
    let xv = self.val(x);
    let is_z = self.alloc_witness(|| {
      if xv.unwrap_or(Fr::ZERO).is_zero() { Fr::ONE } else { Fr::ZERO }
    });
    let inv = self
      .alloc_witness(|| xv.unwrap_or(Fr::ZERO).inverse().unwrap_or(Fr::ZERO));
    // x * inv = 1 - is_z
    let one = self.one();
    let one_minus_z = self.sub(&one, &is_z);
    self.enforce(x, &inv, &one_minus_z);
    // x * is_z = 0
    let zero = self.zero();
    self.enforce(x, &is_z, &zero);
    is_z
  }

  /// Decompose `x` into `num_bits` little-endian boolean wires `[b_0, ..., b_{num_bits-1}]`,
  /// enforcing `0 <= x < 2^num_bits` and `Σ 2^i b_i = x`.
  pub fn to_bits_le(&mut self, x: &Lc, num_bits: usize) -> Vec<Lc> {
    assert!(num_bits <= 254, "Fr bit decomposition max is 254 bits");
    if let Some(cx) = x.const_val {
      let raw = cx.into_bigint();
      return (0..num_bits).map(|i| self.bool_const(raw.get_bit(i))).collect();
    }
    let xv = self.val(x).map(|v| v.into_bigint());
    let mut bits = Vec::with_capacity(num_bits);
    let mut acc_terms: Vec<(&Lc, Fr)> = Vec::with_capacity(num_bits);
    for i in 0..num_bits {
      let b = self.alloc_bool(|| xv.is_some_and(|bi| bi.get_bit(i)));
      bits.push(b);
    }
    let mut pow2 = Fr::ONE;
    for b in &bits {
      acc_terms.push((b, pow2));
      pow2 = pow2.double();
    }
    let packed = self.linear_comb(&acc_terms);
    self.enforce_eq(&packed, x);
    bits
  }

  /// Pack little-endian boolean wires `[b_0, ...]` into a native `Fr` linear
  /// combination `Σ b_i · (2^i mod r)` (zero constraints).
  pub fn pack_bits_le(&self, bits_le: &[Lc]) -> Lc {
    let mut items = Vec::with_capacity(bits_le.len());
    let mut pow2 = Fr::ONE;
    for b in bits_le {
      items.push((b, pow2));
      pow2 = pow2.double();
    }
    self.linear_comb(&items)
  }

  /// Enforce `Σ_{i=0}^{n-1} 2^i bits_le[i] <= max_inclusive` where
  /// `max_bits_le` is the fixed little-endian bit representation of
  /// `max_inclusive` (`bits_le.len() == max_bits_le.len()`).
  ///
  /// Uses a sound MSB-to-LSB equality prefix tracker:
  /// - At `max_bit == 0`: enforces `eq_prefix * b_i = 0`, `eq_next = eq_prefix`.
  /// - At `max_bit == 1`: `eq_next = eq_prefix * b_i`.
  pub fn enforce_le_const_bits(
    &mut self,
    bits_le: &[Lc],
    max_bits_le: &[bool],
  ) {
    assert_eq!(bits_le.len(), max_bits_le.len());
    let mut eq_prefix = self.one();
    let zero = self.zero();
    for (&m_bit, b_var) in max_bits_le.iter().zip(bits_le.iter()).rev() {
      if !m_bit {
        self.enforce(&eq_prefix, b_var, &zero);
      } else {
        eq_prefix = self.mul(&eq_prefix, b_var);
      }
    }
  }

  /// Decompose a native `Fr` element into canonical 32 big-endian bytes
  /// (`[Sha256Byte; 32]`), enforcing strict canonical representation `< r`.
  pub fn fr_to_be_bytes(&mut self, x: &Lc) -> [Sha256Byte; 32] {
    let bits_le = self.to_bits_le(x, 254);
    let r_minus_1_bits = fr_modulus_minus_one_bits_le();
    self.enforce_le_const_bits(&bits_le, &r_minus_1_bits);
    bits_le_254_to_be_bytes(self, &bits_le)
  }

  /// Reduce an arbitrary big-endian byte slice (e.g., 32-byte or 48-byte
  /// SHA-256 output) modulo `r` into a native `Fr` element (zero constraints,
  /// matching `Fr::from_be_bytes_mod_order`).
  pub fn be_bytes_to_fr_mod_order(&self, bytes_be: &[Sha256Byte]) -> Lc {
    let mut items = Vec::with_capacity(bytes_be.len() * 8);
    let mut pow2 = Fr::ONE;
    for byte in bytes_be.iter().rev() {
      for bit in &byte.bits_le {
        items.push((bit, pow2));
        pow2 = pow2.double();
      }
    }
    self.linear_comb(&items)
  }

  /// Finalize a `ConstraintsOnly` builder into an [`R1cs`].
  pub fn finish_r1cs(self) -> Result<R1cs, String> {
    if let Some(err) = self.first_error {
      return Err(err);
    }
    let r1cs = self.r1cs.ok_or_else(|| {
      "builder was not configured to record constraints".to_owned()
    })?;
    r1cs.validate()?;
    Ok(r1cs)
  }

  /// Finalize a `WitnessOnly` or `Both` builder into the full wire assignment.
  pub fn finish_witness(self) -> Result<Vec<Fr>, String> {
    if let Some(err) = self.first_error {
      return Err(err);
    }
    self
      .assignment
      .ok_or_else(|| "builder was not configured to record witness".to_owned())
  }

  /// Finalize a `Both` builder into `(R1cs, Vec<Fr>)` and verify satisfaction.
  pub fn finish_both(self) -> Result<(R1cs, Vec<Fr>), String> {
    if let Some(err) = self.first_error {
      return Err(err);
    }
    let r1cs = self.r1cs.ok_or_else(|| {
      "builder was not configured to record constraints".to_owned()
    })?;
    let assignment = self.assignment.ok_or_else(|| {
      "builder was not configured to record witness".to_owned()
    })?;
    r1cs.is_satisfied(&assignment)?;
    Ok((r1cs, assignment))
  }
}

/// Little-endian 254 bits of `Fr::MODULUS - 1`.
pub fn fr_modulus_minus_one_bits_le() -> [bool; 254] {
  let mut m = Fr::MODULUS;
  // Fr::MODULUS is odd (LSB == 1), so subtracting 1 clears bit 0.
  m.0[0] -= 1;
  std::array::from_fn(|i| m.get_bit(i))
}

/// Little-endian 254 bits of `Fq::MODULUS - 1`.
pub fn fq_modulus_minus_one_bits_le() -> [bool; 254] {
  let mut m = ark_bn254::Fq::MODULUS;
  // Fq::MODULUS is odd (LSB == 1), so subtracting 1 clears bit 0.
  m.0[0] -= 1;
  std::array::from_fn(|i| m.get_bit(i))
}

/// Pack 254 little-endian bits (with implicit leading zeros at bits 254, 255)
/// into 32 big-endian [`Sha256Byte`]s.
pub fn bits_le_254_to_be_bytes(
  cs: &R1csBuilder,
  bits_le: &[Lc],
) -> [Sha256Byte; 32] {
  assert_eq!(bits_le.len(), 254);
  let zero = cs.zero();
  std::array::from_fn(|be_idx| {
    let le_byte = 31 - be_idx;
    let base = le_byte * 8;
    let bits = std::array::from_fn(|bit_idx| {
      let pos = base + bit_idx;
      if pos < 254 { bits_le[pos].clone() } else { zero.clone() }
    });
    Sha256Byte { bits_le: bits }
  })
}

/// One byte as 8 little-endian boolean wires (`bits_le[0]` = LSB, `bits_le[7]` = MSB).
#[derive(Clone, Debug)]
pub struct Sha256Byte {
  pub bits_le: [Lc; 8],
}

impl Sha256Byte {
  /// Construct a compile-time constant byte.
  pub fn constant(cs: &R1csBuilder, byte: u8) -> Self {
    Self {
      bits_le: std::array::from_fn(|i| cs.bool_const(((byte >> i) & 1) == 1)),
    }
  }

  /// Extract concrete byte value if in witness mode.
  pub fn value(&self, cs: &R1csBuilder) -> Option<u8> {
    if !cs.has_witness() {
      return None;
    }
    let mut out = 0u8;
    for (i, b) in self.bits_le.iter().enumerate() {
      if cs.val(b)? == Fr::ONE {
        out |= 1u8 << i;
      }
    }
    Some(out)
  }
}

/// One 32-bit SHA-256 word as 32 little-endian boolean wires + packed scalar LC.
#[derive(Clone, Debug)]
pub struct Sha256Word {
  pub bits_le: [Lc; 32],
  pub packed: Lc,
}

impl Sha256Word {
  /// Construct a compile-time constant 32-bit word.
  pub fn constant(cs: &R1csBuilder, word: u32) -> Self {
    Self {
      bits_le: std::array::from_fn(|i| cs.bool_const(((word >> i) & 1) == 1)),
      packed: cs.constant(Fr::from(u64::from(word))),
    }
  }

  /// Assemble a 32-bit word from 4 big-endian [`Sha256Byte`]s (zero constraints).
  pub fn from_be_bytes(cs: &R1csBuilder, bytes: &[Sha256Byte; 4]) -> Self {
    let bits_le: [Lc; 32] = std::array::from_fn(|i| {
      let byte_idx = 3 - (i / 8);
      bytes[byte_idx].bits_le[i % 8].clone()
    });
    let packed = cs.pack_bits_le(&bits_le);
    Self { bits_le, packed }
  }

  /// Split a 32-bit word into 4 big-endian [`Sha256Byte`]s (zero constraints).
  pub fn to_be_bytes(&self) -> [Sha256Byte; 4] {
    std::array::from_fn(|be_idx| {
      let base = (3 - be_idx) * 8;
      Sha256Byte {
        bits_le: std::array::from_fn(|i| self.bits_le[base + i].clone()),
      }
    })
  }

  /// Right-rotate by `r` bits (zero constraints).
  fn rotr(&self, r: usize) -> [Lc; 32] {
    std::array::from_fn(|i| self.bits_le[(i + r) % 32].clone())
  }

  /// Logical right-shift by `s` bits (zero constraints).
  fn shr(&self, cs: &R1csBuilder, s: usize) -> [Lc; 32] {
    let zero = cs.zero();
    std::array::from_fn(|i| {
      if i + s < 32 { self.bits_le[i + s].clone() } else { zero.clone() }
    })
  }
}

/// Bitwise `XOR3` of three 32-bit bit arrays, returning ONLY the packed
/// 32-bit integer LC (saving wire allocations where bits are not needed).
fn xor3_packed(
  cs: &mut R1csBuilder,
  a: &[Lc; 32],
  b: &[Lc; 32],
  c: &[Lc; 32],
) -> Lc {
  let mut out_bits = Vec::with_capacity(32);
  for i in 0..32 {
    out_bits.push(cs.xor3(&a[i], &b[i], &c[i]));
  }
  cs.pack_bits_le(&out_bits)
}

/// SHA-256 `Ch(e, f, g)` returning ONLY the packed 32-bit integer LC.
fn ch_word_packed(
  cs: &mut R1csBuilder,
  e: &Sha256Word,
  f: &Sha256Word,
  g: &Sha256Word,
) -> Lc {
  let mut out_bits = Vec::with_capacity(32);
  for i in 0..32 {
    out_bits.push(cs.ch_bit(&e.bits_le[i], &f.bits_le[i], &g.bits_le[i]));
  }
  cs.pack_bits_le(&out_bits)
}

/// SHA-256 `Maj(a, b, c)` returning ONLY the packed 32-bit integer LC.
fn maj_word_packed(
  cs: &mut R1csBuilder,
  a: &Sha256Word,
  b: &Sha256Word,
  c: &Sha256Word,
) -> Lc {
  let mut out_bits = Vec::with_capacity(32);
  for i in 0..32 {
    out_bits.push(cs.maj_bit(&a.bits_le[i], &b.bits_le[i], &c.bits_le[i]));
  }
  cs.pack_bits_le(&out_bits)
}

/// Add `operands.len()` unsigned 32-bit integers modulo `2^32`, returning the
/// reduced 32-bit [`Sha256Word`]. Requires `operands.len() <= 8` (max sum
/// `< 2^35`, so at most `35` bits are decomposed).
fn add_mod_2_32(cs: &mut R1csBuilder, operands: &[&Lc]) -> Sha256Word {
  let count = operands.len();
  assert!((1..=8).contains(&count), "add_mod_2_32 supports 1..=8 operands");
  let extra_bits = match count {
    1 => 0,
    2 => 1,
    3..=4 => 2,
    5..=8 => 3,
    _ => unreachable!(),
  };
  let items: Vec<(&Lc, Fr)> =
    operands.iter().map(|&op| (op, Fr::ONE)).collect();
  let sum = cs.linear_comb(&items);
  if let Some(c) = sum.const_val {
    let low32 =
      u32::try_from(c.into_bigint().0[0] & 0xffff_ffff).expect("masked to u32");
    return Sha256Word::constant(cs, low32);
  }
  let all_bits = cs.to_bits_le(&sum, 32 + extra_bits);
  let bits_le: [Lc; 32] = std::array::from_fn(|i| all_bits[i].clone());
  let packed = cs.pack_bits_le(&bits_le);
  Sha256Word { bits_le, packed }
}

/// FIPS 180-4 single-block SHA-256 compression in R1CS (~26,416 constraints
/// for an all-variable block, fewer when state or padding words are constant).
pub fn sha256_compress(
  cs: &mut R1csBuilder,
  state: &[Sha256Word; 8],
  block: &[Sha256Word; 16],
) -> [Sha256Word; 8] {
  let mut w: Vec<Sha256Word> = Vec::with_capacity(64);
  w.extend_from_slice(block);

  // Message schedule expansion W[16..64].
  for i in 16..64 {
    let w15 = &w[i - 15];
    let s0 = xor3_packed(cs, &w15.rotr(7), &w15.rotr(18), &w15.shr(cs, 3));
    let w2 = &w[i - 2];
    let s1 = xor3_packed(cs, &w2.rotr(17), &w2.rotr(19), &w2.shr(cs, 10));
    let next =
      add_mod_2_32(cs, &[&w[i - 16].packed, &s0, &w[i - 7].packed, &s1]);
    w.push(next);
  }

  let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state.clone();

  for i in 0..64 {
    let s1 = xor3_packed(cs, &e.rotr(6), &e.rotr(11), &e.rotr(25));
    let ch = ch_word_packed(cs, &e, &f, &g);
    let ki = cs.constant(Fr::from(u64::from(SHA256_K[i])));

    let s0 = xor3_packed(cs, &a.rotr(2), &a.rotr(13), &a.rotr(22));
    let maj = maj_word_packed(cs, &a, &b, &c);

    let new_e =
      add_mod_2_32(cs, &[&d.packed, &h.packed, &s1, &ch, &ki, &w[i].packed]);
    let new_a =
      add_mod_2_32(cs, &[&h.packed, &s1, &ch, &ki, &w[i].packed, &s0, &maj]);

    h = g;
    g = f;
    f = e;
    e = new_e;
    d = c;
    c = b;
    b = a;
    a = new_a;
  }

  let final_regs = [&a, &b, &c, &d, &e, &f, &g, &h];
  std::array::from_fn(|k| {
    add_mod_2_32(cs, &[&state[k].packed, &final_regs[k].packed])
  })
}

/// Pure-Rust SHA-256 block compression for computing compile-time midstates
/// over fixed full 64-byte prefixes (such as the 9-block PLONK VK prefix in
/// `derive_gamma` and the 1-block `Z_pad` prefix in `hash_fr_bsb22`).
pub fn sha256_compress_host(state: &mut [u32; 8], block: &[u8; 64]) {
  let mut w = [0u32; 64];
  for i in 0..16 {
    w[i] = u32::from_be_bytes([
      block[4 * i],
      block[4 * i + 1],
      block[4 * i + 2],
      block[4 * i + 3],
    ]);
  }
  for i in 16..64 {
    let s0 =
      w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
    let s1 =
      w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
  }
  let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
  for i in 0..64 {
    let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let ch = (e & f) ^ ((!e) & g);
    let temp1 = h
      .wrapping_add(s1)
      .wrapping_add(ch)
      .wrapping_add(SHA256_K[i])
      .wrapping_add(w[i]);
    let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    let temp2 = s0.wrapping_add(maj);

    h = g;
    g = f;
    f = e;
    e = d.wrapping_add(temp1);
    d = c;
    c = b;
    b = a;
    a = temp1.wrapping_add(temp2);
  }
  let regs = [a, b, c, d, e, f, g, h];
  for k in 0..8 {
    state[k] = state[k].wrapping_add(regs[k]);
  }
}

/// Precompute the SHA-256 midstate after hashing `full_blocks` (length must be
/// a multiple of 64 bytes).
pub fn sha256_midstate_host(full_blocks: &[u8]) -> [u32; 8] {
  assert!(
    full_blocks.len().is_multiple_of(64),
    "SHA-256 midstate input must be a multiple of 64 bytes"
  );
  let mut state = SHA256_IV;
  let (blocks, rem) = full_blocks.as_chunks::<64>();
  debug_assert!(rem.is_empty());
  for block in blocks {
    sha256_compress_host(&mut state, block);
  }
  state
}

/// Hash `tail_bytes` starting from an already-compressed `midstate` covering
/// `prefix_bytes_hashed` bytes (must be a multiple of 64), applying standard
/// FIPS 180-4 padding over total length `prefix_bytes_hashed + tail_bytes.len()`.
pub fn sha256_hash_with_midstate(
  cs: &mut R1csBuilder,
  midstate: [u32; 8],
  prefix_bytes_hashed: usize,
  tail_bytes: &[Sha256Byte],
) -> [Sha256Byte; 32] {
  assert!(
    prefix_bytes_hashed.is_multiple_of(64),
    "prefix_bytes_hashed must be a multiple of 64"
  );
  let total_bytes = prefix_bytes_hashed + tail_bytes.len();
  let total_bits = u64::try_from(total_bytes)
    .expect("total bytes fits u64")
    .checked_mul(8)
    .expect("total bits fits u64");

  let mut padded: Vec<Sha256Byte> = Vec::with_capacity(tail_bytes.len() + 72);
  padded.extend_from_slice(tail_bytes);
  padded.push(Sha256Byte::constant(cs, 0x80));
  while padded.len() % 64 != 56 {
    padded.push(Sha256Byte::constant(cs, 0x00));
  }
  for b in total_bits.to_be_bytes() {
    padded.push(Sha256Byte::constant(cs, b));
  }
  debug_assert!(padded.len().is_multiple_of(64));

  let mut state: [Sha256Word; 8] =
    std::array::from_fn(|k| Sha256Word::constant(cs, midstate[k]));

  let (padded_blocks, rem) = padded.as_chunks::<64>();
  debug_assert!(rem.is_empty());
  for block_bytes in padded_blocks {
    let words: [Sha256Word; 16] = std::array::from_fn(|i| {
      let chunk: [Sha256Byte; 4] = [
        block_bytes[4 * i].clone(),
        block_bytes[4 * i + 1].clone(),
        block_bytes[4 * i + 2].clone(),
        block_bytes[4 * i + 3].clone(),
      ];
      Sha256Word::from_be_bytes(cs, &chunk)
    });
    state = sha256_compress(cs, &state, &words);
  }

  let mut out_vec = Vec::with_capacity(32);
  for word in &state {
    out_vec.extend_from_slice(&word.to_be_bytes());
  }
  out_vec.try_into().expect("32 digest bytes")
}

/// Standard SHA-256 hash starting from `SHA256_IV`.
pub fn sha256_hash(
  cs: &mut R1csBuilder,
  msg_bytes: &[Sha256Byte],
) -> [Sha256Byte; 32] {
  sha256_hash_with_midstate(cs, SHA256_IV, 0, msg_bytes)
}

#[cfg(test)]
mod tests {
  use super::*;
  use sha2::{Digest, Sha256};

  #[test]
  fn sha256_single_block_and_midstate_match_sha2_crate() {
    let msg: Vec<u8> =
      (0..135u8).map(|i| i.wrapping_mul(37).wrapping_add(11)).collect();
    let expected: [u8; 32] = Sha256::digest(&msg).into();

    // Split into 2 full prefix blocks (128 bytes) + 7-byte dynamic tail.
    let midstate = sha256_midstate_host(&msg[..128]);

    let synthesize = |mode: BuilderMode, tail_vals: Option<&[u8]>| {
      let mut cs = R1csBuilder::new(mode, 1);
      let out_pub = cs.public_input(
        0,
        tail_vals.map(|_| Fr::from_be_bytes_mod_order(&expected)),
      );
      let mut tail_bytes = Vec::with_capacity(7);
      for i in 0..7 {
        let byte_val = tail_vals.map(|t| t[i]);
        let bits_le = std::array::from_fn(|b| {
          cs.alloc_bool(|| byte_val.is_some_and(|v| ((v >> b) & 1) == 1))
        });
        tail_bytes.push(Sha256Byte { bits_le });
      }
      let digest =
        sha256_hash_with_midstate(&mut cs, midstate, 128, &tail_bytes);
      let reduced = cs.be_bytes_to_fr_mod_order(&digest);
      cs.enforce_eq(&reduced, &out_pub);
      cs
    };

    let cs_both = synthesize(BuilderMode::Both, Some(&msg[128..]));
    let num_constraints = cs_both.num_constraints();
    let (r1cs_both, wit_both) = cs_both.finish_both().expect("both satisfied");
    assert!(
      num_constraints < 27_000,
      "single-block SHA-256 should be <27k constraints, got {num_constraints}"
    );

    let r1cs_only = synthesize(BuilderMode::ConstraintsOnly, None)
      .finish_r1cs()
      .expect("r1cs only");
    let wit_only = synthesize(BuilderMode::WitnessOnly, Some(&msg[128..]))
      .finish_witness()
      .expect("wit only");

    assert_eq!(r1cs_only, r1cs_both);
    assert_eq!(wit_only, wit_both);
    r1cs_only.is_satisfied(&wit_only).expect("cross-mode satisfied");

    // Mutate one tail byte -> must fail satisfaction.
    let mut bad_tail = msg[128..].to_vec();
    bad_tail[3] ^= 0x01;
    let bad_res =
      synthesize(BuilderMode::WitnessOnly, Some(&bad_tail)).finish_witness();
    assert!(bad_res.is_err(), "mutated SHA-256 preimage must be rejected");
  }

  #[test]
  fn fr_canonical_be_bytes_and_modulus_boundary() {
    let val = Fr::from(0x1234_5678_9abc_def0u64) * Fr::from(999_983u64);
    let expected_be = val.into_bigint().to_bytes_be();

    let mut cs = R1csBuilder::both(1);
    let x = cs.public_input(0, Some(val));
    let bytes = cs.fr_to_be_bytes(&x);
    for (i, b) in bytes.iter().enumerate() {
      assert_eq!(b.value(&cs).unwrap(), expected_be[i]);
    }
    let back = cs.be_bytes_to_fr_mod_order(&bytes);
    cs.enforce_eq(&back, &x);
    cs.finish_both().expect("fr canonical roundtrip");

    // Verify r - 1 passes `enforce_le_const_bits` and exact `r` is rejected.
    let r_minus_1 = fr_modulus_minus_one_bits_le();
    let mut cs_ok = R1csBuilder::both(0);
    let bits_ok: Vec<Lc> =
      r_minus_1.iter().map(|&b| cs_ok.alloc_bool(|| b)).collect();
    cs_ok.enforce_le_const_bits(&bits_ok, &r_minus_1);
    cs_ok.finish_both().expect("r - 1 accepted");

    let mut cs_bad = R1csBuilder::both(0);
    let r_mod = Fr::MODULUS;
    let bits_bad: Vec<Lc> =
      (0..254).map(|i| cs_bad.alloc_bool(|| r_mod.get_bit(i))).collect();
    cs_bad.enforce_le_const_bits(&bits_bad, &r_minus_1);
    assert!(
      cs_bad.finish_both().is_err(),
      "exact Fr::MODULUS must fail canonical < r check"
    );
  }
}
