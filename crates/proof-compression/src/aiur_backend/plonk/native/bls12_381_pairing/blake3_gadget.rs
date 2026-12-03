//! Pure PLONK-SCS BLAKE3-256 hash gadget over BLS12-381 `Fr`.
//!
//! Matches `blake3::hash` and `IxCCAiur.Compression.PairingPure.terminalClaimBindingDigest`
//! bit-for-bit for single-chunk messages (`<= 1024` bytes, including the exact
//! 330-byte `terminalClaimBindingDigest` payload).

use super::builder::{PlonkScsBuilder, Wire};
use ark_bls12_381::Fr;
use ark_ff::{AdditiveGroup, Field};

const IV: [u32; 8] = [
  0x6A09_E667,
  0xBB67_AE85,
  0x3C6E_F372,
  0xA54F_F53A,
  0x510E_527F,
  0x9B05_688C,
  0x1F83_D9AB,
  0x5BE0_CD19,
];

const MSG_PERM: [usize; 16] =
  [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

const FLAG_CHUNK_START: u32 = 1 << 0;
const FLAG_CHUNK_END: u32 = 1 << 1;
const FLAG_ROOT: u32 = 1 << 3;

/// One boolean bit in the BLAKE3 gadget, supporting compile-time constant
/// folding so fixed IV / domain / counter / flag bits cost zero gates.
#[derive(Clone, Copy, Debug)]
pub enum Bit {
  Const(bool),
  Var(Wire),
}

impl Bit {
  #[inline]
  pub fn from_bool(b: bool) -> Self {
    Self::Const(b)
  }

  #[inline]
  pub fn as_wire(self, cs: &PlonkScsBuilder) -> Wire {
    match self {
      Self::Const(false) => cs.zero(),
      Self::Const(true) => cs.one(),
      Self::Var(w) => w,
    }
  }

  #[inline]
  pub fn value(self, cs: &PlonkScsBuilder) -> Option<bool> {
    match self {
      Self::Const(b) => Some(b),
      Self::Var(w) => cs.value(w).map(|f| f == Fr::ONE),
    }
  }

  #[inline]
  pub fn xor(self, cs: &mut PlonkScsBuilder, rhs: Self) -> Self {
    match (self, rhs) {
      (Self::Const(a), Self::Const(b)) => Self::Const(a ^ b),
      (Self::Const(false), x) | (x, Self::Const(false)) => x,
      (Self::Const(true), Self::Var(w)) | (Self::Var(w), Self::Const(true)) => {
        Self::Var(cs.not_bit(w))
      },
      (Self::Var(a), Self::Var(b)) => Self::Var(cs.xor_bit(a, b)),
    }
  }
}

/// One byte as 8 little-endian [`Bit`]s.
#[derive(Clone, Copy, Debug)]
pub struct ByteBits {
  pub bits_le: [Bit; 8],
}

impl ByteBits {
  pub fn constant(b: u8) -> Self {
    Self { bits_le: core::array::from_fn(|i| Bit::Const(((b >> i) & 1) == 1)) }
  }

  pub fn from_wires(wires_le: [Wire; 8]) -> Self {
    Self { bits_le: wires_le.map(Bit::Var) }
  }

  pub fn alloc_witness(cs: &mut PlonkScsBuilder, val: Option<u8>) -> Self {
    let bits_le = core::array::from_fn(|i| {
      Bit::Var(cs.alloc_bool(|| ((val.unwrap() >> i) & 1) == 1))
    });
    Self { bits_le }
  }

  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<u8> {
    if !cs.has_witness() {
      return None;
    }
    let mut out = 0u8;
    for (i, bit) in self.bits_le.iter().enumerate() {
      if bit.value(cs)? {
        out |= 1u8 << i;
      }
    }
    Some(out)
  }
}

/// One 32-bit word with little-endian [`Bit`]s and a lazily cached packed `Fr`
/// value (`Σ bits_le[i] * 2^i`).
#[derive(Clone, Copy, Debug)]
pub struct U32Word {
  pub bits_le: [Bit; 32],
  const_val: Option<u32>,
  packed: Option<Wire>,
}

impl U32Word {
  pub fn constant(v: u32) -> Self {
    Self {
      bits_le: core::array::from_fn(|i| Bit::Const(((v >> i) & 1) == 1)),
      const_val: Some(v),
      packed: None,
    }
  }

  pub fn from_le_bytes(bytes: [ByteBits; 4]) -> Self {
    let mut all_const = true;
    let mut cval = 0u32;
    let bits_le = core::array::from_fn(|i| {
      let bit = bytes[i / 8].bits_le[i % 8];
      match bit {
        Bit::Const(b) => {
          if b {
            cval |= 1u32 << i;
          }
        },
        Bit::Var(_) => {
          all_const = false;
        },
      }
      bit
    });
    Self {
      bits_le,
      const_val: if all_const { Some(cval) } else { None },
      packed: None,
    }
  }

  pub fn from_bits_le(bits_le: [Bit; 32]) -> Self {
    let mut all_const = true;
    let mut cval = 0u32;
    for (i, &bit) in bits_le.iter().enumerate() {
      match bit {
        Bit::Const(b) => {
          if b {
            cval |= 1u32 << i;
          }
        },
        Bit::Var(_) => {
          all_const = false;
        },
      }
    }
    Self {
      bits_le,
      const_val: if all_const { Some(cval) } else { None },
      packed: None,
    }
  }

  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<u32> {
    if let Some(c) = self.const_val {
      return Some(c);
    }
    if !cs.has_witness() {
      return None;
    }
    let mut out = 0u32;
    for (i, bit) in self.bits_le.iter().enumerate() {
      if bit.value(cs)? {
        out |= 1u32 << i;
      }
    }
    Some(out)
  }

  pub fn packed(&mut self, cs: &mut PlonkScsBuilder) -> Wire {
    if let Some(w) = self.packed {
      return w;
    }
    if let Some(c) = self.const_val {
      let w = cs.constant(Fr::from(u64::from(c)));
      self.packed = Some(w);
      return w;
    }
    let mut terms = Vec::with_capacity(32);
    let mut const_acc = 0u64;
    let mut pow2 = Fr::ONE;
    for (i, &bit) in self.bits_le.iter().enumerate() {
      match bit {
        Bit::Const(false) => {},
        Bit::Const(true) => const_acc += 1u64 << i,
        Bit::Var(w) => terms.push((w, pow2)),
      }
      pow2 = pow2.double();
    }
    let w = cs.lin_comb(&terms, Fr::from(const_acc));
    self.packed = Some(w);
    w
  }

  pub fn xor(&self, cs: &mut PlonkScsBuilder, rhs: &Self) -> Self {
    if let (Some(a), Some(b)) = (self.const_val, rhs.const_val) {
      return Self::constant(a ^ b);
    }
    let bits_le =
      core::array::from_fn(|i| self.bits_le[i].xor(cs, rhs.bits_le[i]));
    Self::from_bits_le(bits_le)
  }

  pub fn rotr(&self, shift: usize) -> Self {
    let shift = shift & 31;
    if let Some(v) = self.const_val {
      let shift_u32 = u32::try_from(shift).expect("shift < 32");
      return Self::constant(v.rotate_right(shift_u32));
    }
    let bits_le = core::array::from_fn(|i| self.bits_le[(i + shift) & 31]);
    Self { bits_le, const_val: None, packed: None }
  }
}

/// 2-input wrapping 32-bit addition `(a + b) mod 2^32`.
fn add2(cs: &mut PlonkScsBuilder, a: &mut U32Word, b: &mut U32Word) -> U32Word {
  if let (Some(av), Some(bv)) = (a.const_val, b.const_val) {
    return U32Word::constant(av.wrapping_add(bv));
  }
  let sum_opt = if cs.has_witness() {
    Some(u64::from(a.value(cs).unwrap()) + u64::from(b.value(cs).unwrap()))
  } else {
    None
  };
  let pa = a.packed(cs);
  let pb = b.packed(cs);
  let (bits_vec, out_packed) = cs.alloc_bits_le(32, || {
    let lo = (sum_opt.unwrap() & 0xffff_ffff) as u32;
    (0..32).map(|i| ((lo >> i) & 1) == 1).collect()
  });
  let carry = cs.alloc_bool(|| ((sum_opt.unwrap() >> 32) & 1) == 1);
  let two32 = Fr::from(1u64 << 32);
  cs.enforce_lin_zero(
    &[(pa, Fr::ONE), (pb, Fr::ONE), (out_packed, -Fr::ONE), (carry, -two32)],
    Fr::ZERO,
    "blake3 add2",
  );
  let bits_le = core::array::from_fn(|i| Bit::Var(bits_vec[i]));
  U32Word { bits_le, const_val: None, packed: Some(out_packed) }
}

/// 3-input wrapping 32-bit addition `(a + b + m) mod 2^32`.
fn add3(
  cs: &mut PlonkScsBuilder,
  a: &mut U32Word,
  b: &mut U32Word,
  m: &mut U32Word,
) -> U32Word {
  if let (Some(av), Some(bv), Some(mv)) =
    (a.const_val, b.const_val, m.const_val)
  {
    return U32Word::constant(av.wrapping_add(bv).wrapping_add(mv));
  }
  let sum_opt = if cs.has_witness() {
    Some(
      u64::from(a.value(cs).unwrap())
        + u64::from(b.value(cs).unwrap())
        + u64::from(m.value(cs).unwrap()),
    )
  } else {
    None
  };
  let pa = a.packed(cs);
  let pb = b.packed(cs);
  let pm = m.packed(cs);
  let (bits_vec, out_packed) = cs.alloc_bits_le(32, || {
    let lo = (sum_opt.unwrap() & 0xffff_ffff) as u32;
    (0..32).map(|i| ((lo >> i) & 1) == 1).collect()
  });
  let c0 = cs.alloc_bool(|| ((sum_opt.unwrap() >> 32) & 1) == 1);
  let c1 = cs.alloc_bool(|| ((sum_opt.unwrap() >> 33) & 1) == 1);
  let two32 = Fr::from(1u64 << 32);
  let two33 = two32.double();
  cs.enforce_lin_zero(
    &[
      (pa, Fr::ONE),
      (pb, Fr::ONE),
      (pm, Fr::ONE),
      (out_packed, -Fr::ONE),
      (c0, -two32),
      (c1, -two33),
    ],
    Fr::ZERO,
    "blake3 add3",
  );
  let bits_le = core::array::from_fn(|i| Bit::Var(bits_vec[i]));
  U32Word { bits_le, const_val: None, packed: Some(out_packed) }
}

fn quarter_round(
  cs: &mut PlonkScsBuilder,
  s: &mut [U32Word; 16],
  a: usize,
  b: usize,
  c: usize,
  d: usize,
  mx: &mut U32Word,
  my: &mut U32Word,
) {
  let mut sa = s[a];
  let mut sb = s[b];
  let mut sc = s[c];
  let mut sd = s[d];

  sa = add3(cs, &mut sa, &mut sb, mx);
  sd = sd.xor(cs, &sa).rotr(16);
  sc = add2(cs, &mut sc, &mut sd);
  sb = sb.xor(cs, &sc).rotr(12);
  sa = add3(cs, &mut sa, &mut sb, my);
  sd = sd.xor(cs, &sa).rotr(8);
  sc = add2(cs, &mut sc, &mut sd);
  sb = sb.xor(cs, &sc).rotr(7);

  s[a] = sa;
  s[b] = sb;
  s[c] = sc;
  s[d] = sd;
}

fn compress_cv(
  cs: &mut PlonkScsBuilder,
  cv: &[U32Word; 8],
  block_words: &[U32Word; 16],
  block_len: u32,
  flags: u32,
) -> [U32Word; 8] {
  let mut s = [
    cv[0],
    cv[1],
    cv[2],
    cv[3],
    cv[4],
    cv[5],
    cv[6],
    cv[7],
    U32Word::constant(IV[0]),
    U32Word::constant(IV[1]),
    U32Word::constant(IV[2]),
    U32Word::constant(IV[3]),
    U32Word::constant(0),
    U32Word::constant(0),
    U32Word::constant(block_len),
    U32Word::constant(flags),
  ];

  // Pre-pack block message words once across all 7 rounds so each message
  // word is packed at most once per block.
  let mut m = *block_words;
  for w in &mut m {
    let _ = w.packed(cs);
  }

  for round in 0..7 {
    let mut m0 = m[0];
    let mut m1 = m[1];
    let mut m2 = m[2];
    let mut m3 = m[3];
    let mut m4 = m[4];
    let mut m5 = m[5];
    let mut m6 = m[6];
    let mut m7 = m[7];
    let mut m8 = m[8];
    let mut m9 = m[9];
    let mut m10 = m[10];
    let mut m11 = m[11];
    let mut m12 = m[12];
    let mut m13 = m[13];
    let mut m14 = m[14];
    let mut m15 = m[15];

    quarter_round(cs, &mut s, 0, 4, 8, 12, &mut m0, &mut m1);
    quarter_round(cs, &mut s, 1, 5, 9, 13, &mut m2, &mut m3);
    quarter_round(cs, &mut s, 2, 6, 10, 14, &mut m4, &mut m5);
    quarter_round(cs, &mut s, 3, 7, 11, 15, &mut m6, &mut m7);
    quarter_round(cs, &mut s, 0, 5, 10, 15, &mut m8, &mut m9);
    quarter_round(cs, &mut s, 1, 6, 11, 12, &mut m10, &mut m11);
    quarter_round(cs, &mut s, 2, 7, 8, 13, &mut m12, &mut m13);
    quarter_round(cs, &mut s, 3, 4, 9, 14, &mut m14, &mut m15);

    if round < 6 {
      let next = core::array::from_fn(|i| m[MSG_PERM[i]]);
      m = next;
    }
  }

  core::array::from_fn(|i| s[i].xor(cs, &s[i + 8]))
}

/// Compute the exact 32-byte BLAKE3-256 digest of `msg` (`msg.len() <= 1024`,
/// single chunk) in PLONK-SCS, returning the 8 little-endian `u32` digest words.
pub fn blake3_hash_single_chunk(
  cs: &mut PlonkScsBuilder,
  msg: &[ByteBits],
) -> [U32Word; 8] {
  assert!(
    msg.len() <= 1024,
    "blake3_hash_single_chunk supports <= 1024 bytes, got {}",
    msg.len()
  );
  let num_blocks = if msg.is_empty() { 1 } else { msg.len().div_ceil(64) };
  let mut cv = IV.map(U32Word::constant);

  for block_idx in 0..num_blocks {
    let start = block_idx * 64;
    let end = (start + 64).min(msg.len());
    let block_len = u32::try_from(end - start).expect("block len <= 64");
    let mut block_bytes = [ByteBits::constant(0); 64];
    for (i, slot) in block_bytes.iter_mut().enumerate() {
      if start + i < end {
        *slot = msg[start + i];
      }
    }
    let block_words: [U32Word; 16] = core::array::from_fn(|w| {
      U32Word::from_le_bytes([
        block_bytes[4 * w],
        block_bytes[4 * w + 1],
        block_bytes[4 * w + 2],
        block_bytes[4 * w + 3],
      ])
    });
    let mut flags = 0u32;
    if block_idx == 0 {
      flags |= FLAG_CHUNK_START;
    }
    if block_idx + 1 == num_blocks {
      flags |= FLAG_CHUNK_END | FLAG_ROOT;
    }
    cv = compress_cv(cs, &cv, &block_words, block_len, flags);
  }
  cv
}

/// Pack 8 little-endian `u32` digest words into two canonical 128-bit
/// little-endian `Fr` limbs `(lo, hi)` matching `IxPlonkVerifier.sol` and
/// `statement_arguments_for::<Bls12381>`.
pub fn digest_words_to_two_limbs(
  cs: &mut PlonkScsBuilder,
  words: &mut [U32Word; 8],
) -> [Wire; 2] {
  let two32 = Fr::from(1u64 << 32);
  let two64 = two32 * two32;
  let two96 = two64 * two32;
  let p: [Wire; 8] = core::array::from_fn(|i| words[i].packed(cs));
  let lo = cs.lin_comb(
    &[(p[0], Fr::ONE), (p[1], two32), (p[2], two64), (p[3], two96)],
    Fr::ZERO,
  );
  let hi = cs.lin_comb(
    &[(p[4], Fr::ONE), (p[5], two32), (p[6], two64), (p[7], two96)],
    Fr::ZERO,
  );
  [lo, hi]
}
