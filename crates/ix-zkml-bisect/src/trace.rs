//! Deterministic `IxNN`-style layer trace engine for `Ix-Bisect` and `Ix-SLP`.
//!
//! Executes an `L`-layer quantized residual transformer-block pipeline with exact,
//! fixed-reduction-order integer arithmetic (zero floating-point nondeterminism,
//! bit-exact across runs) and commits every layer boundary activation vector `a_i`
//! (`0 <= i <= L`) into `B2M16` digests `h_i` and `layerMerkleRoot`.

use crate::b2m16::{Digest64, b2m16_root};
use crate::layer_merkle::{layer_digest_of_tensor, layer_merkle_root};

/// Private quantized weights for a single deterministic `IxNN`-style transformer layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerWeights {
  /// Row-major `dim x dim` INT8 projection matrix `W_proj`.
  pub w_proj: Vec<i8>,
  /// Per-channel INT16 bias vector of length `dim`.
  pub bias: Vec<i16>,
  /// Deterministic layer salt / residual scaling factor (`1..=7`).
  pub res_shift: u8,
}

/// Deterministic `L`-layer model with private per-layer weights bound by `model_commit_id`.
#[derive(Clone, Debug)]
pub struct DeterministicModel {
  pub num_layers: usize,
  pub hidden_dim: usize,
  layers: Vec<LayerWeights>,
  pub model_commit_id: Digest64,
  pub config_hash: Digest64,
}

/// Full execution trace recording boundary activations `a_0..a_L`, their `B2M16` digests
/// `h_0..h_L`, and the committed `layerMerkleRoot`.
#[derive(Clone, Debug)]
pub struct ExecutionTrace {
  pub num_layers: usize,
  pub hidden_dim: usize,
  /// Serialized boundary activations `a_0 .. a_L` (`len == num_layers + 1`).
  pub activations: Vec<Vec<u8>>,
  /// `B2M16` boundary digests `h_0 .. h_L` (`len == num_layers + 1`).
  pub boundaries: Vec<Digest64>,
  /// Committed `B2M16`-topology Merkle root over `boundaries`.
  pub layer_merkle_root: Digest64,
}

impl DeterministicModel {
  /// Construct a deterministic synthetic `num_layers`-layer model of width `hidden_dim`
  /// from `seed` and compute its canonical offline `B2M16` `model_commit_id` and `config_hash`.
  pub fn new_deterministic(num_layers: usize, hidden_dim: usize, seed: u64) -> Self {
    assert!(num_layers >= 1, "num_layers must be >= 1");
    assert!(hidden_dim >= 4, "hidden_dim must be >= 4");
    let mut state = seed ^ 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
      // SplitMix64 deterministic weight generator (purely for deterministic test fixtures).
      state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
      let mut z = state;
      z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
      z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
      z ^ (z >> 31)
    };

    let mut layers = Vec::with_capacity(num_layers);
    let mut weight_blob = Vec::with_capacity(num_layers * (hidden_dim * hidden_dim + hidden_dim * 2 + 1));
    let shift_for_dim = (10u32 + hidden_dim.ilog2()).min(20) as u8;
    for _ in 0..num_layers {
      let mut w_proj = Vec::with_capacity(hidden_dim * hidden_dim);
      for _ in 0..(hidden_dim * hidden_dim) {
        let v = (next_u64() & 0xFF) as u8;
        let signed = v.cast_signed();
        // Clamp away from -128 to keep symmetric INT8 range [-127, 127].
        let clamped = if signed == i8::MIN { -127 } else { signed };
        w_proj.push(clamped);
        weight_blob.push(clamped.cast_unsigned());
      }
      let mut bias = Vec::with_capacity(hidden_dim);
      for _ in 0..hidden_dim {
        let b = ((next_u64() % 255) as i16) - 127;
        bias.push(b);
        weight_blob.extend_from_slice(&b.to_le_bytes());
      }
      let res_shift = shift_for_dim;
      weight_blob.push(res_shift);
      layers.push(LayerWeights {
        w_proj,
        bias,
        res_shift,
      });
    }

    let model_commit_id = b2m16_root(&weight_blob);
    let mut cfg_bytes = Vec::with_capacity(40);
    cfg_bytes.extend_from_slice(b"IxNN-INT8-Exact-FixedOrder-v1\0");
    let num_layers_u32 = u32::try_from(num_layers).expect("num_layers fits u32");
    let hidden_dim_u32 = u32::try_from(hidden_dim).expect("hidden_dim fits u32");
    cfg_bytes.extend_from_slice(&num_layers_u32.to_le_bytes());
    cfg_bytes.extend_from_slice(&hidden_dim_u32.to_le_bytes());
    let config_hash = b2m16_root(&cfg_bytes);

    Self {
      num_layers,
      hidden_dim,
      layers,
      model_commit_id,
      config_hash,
    }
  }

  /// Borrow private weights for layer `layer_idx` (never exposed to public statements).
  #[inline]
  pub fn layer_weights(&self, layer_idx: usize) -> Option<&LayerWeights> {
    self.layers.get(layer_idx)
  }

  /// Canonical byte serialization of an `i16` activation vector (exact little-endian).
  pub fn encode_activation(act: &[i16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(act.len() * 2);
    for &v in act {
      out.extend_from_slice(&v.to_le_bytes());
    }
    out
  }

  /// Decode canonical little-endian `i16` activation bytes.
  pub fn decode_activation(bytes: &[u8], expected_dim: usize) -> Option<Vec<i16>> {
    if bytes.len() != expected_dim * 2 {
      return None;
    }
    let mut out = Vec::with_capacity(expected_dim);
    for &[lo, hi] in bytes.as_chunks::<2>().0 {
      out.push(i16::from_le_bytes([lo, hi]));
    }
    Some(out)
  }

  /// Exact bit-deterministic single-layer transition (`INT8` matvec in exact `i64` quire +
  /// fixed-order bias + saturating ReLU/GELU-like nonlinearity + residual connection).
  /// Mirrors `IxNN`'s fixed-order reduction invariant: zero nondeterminism across runs.
  pub fn exec_layer_bytes(&self, layer_idx: usize, in_bytes: &[u8]) -> Option<Vec<u8>> {
    let w = self.layers.get(layer_idx)?;
    let x = Self::decode_activation(in_bytes, self.hidden_dim)?;
    let d = self.hidden_dim;
    let mut y = Vec::with_capacity(d);
    for row in 0..d {
      // Exact fixed-order i64 quire accumulation (matches single-limb Goldilocks exact quire!).
      let mut acc: i64 = i64::from(w.bias[row]) * 64;
      let row_off = row * d;
      for (col, &xv) in x.iter().enumerate() {
        acc += i64::from(w.w_proj[row_off + col]) * i64::from(xv);
      }
      // Deterministic arithmetic shift + exact piecewise-linear activation + residual.
      let scaled = acc >> u32::from(w.res_shift);
      let nonlin = if scaled >= 0 { scaled } else { scaled >> 2 };
      // Exact residual update with wrapping-free bounded range (no premature saturation).
      let resid = i64::from(x[row]) + nonlin;
      let clamped = i16::try_from(resid.clamp(i64::from(i16::MIN) + 1, i64::from(i16::MAX)))
        .expect("clamped fits i16");
      y.push(clamped);
    }
    Some(Self::encode_activation(&y))
  }

  /// Deterministically embed arbitrary prompt bytes into the initial `hidden_dim`-wide
  /// `i16` activation tensor `a_0` using `B2M16`.
  pub fn embed_input(&self, prompt: &[u8]) -> Vec<u8> {
    let seed = b2m16_root(prompt);
    let mut act = Vec::with_capacity(self.hidden_dim);
    for i in 0..self.hidden_dim {
      let lo = seed[(i * 2) % 64];
      let hi = seed[(i * 2 + 1) % 64];
      let raw = i16::from_le_bytes([lo, hi]);
      // Scale into compact [-512, 511] activation range so multi-layer activations stay lively.
      act.push(raw >> 6);
    }
    Self::encode_activation(&act)
  }

  /// Execute an honest full `L`-layer forward pass and build its `B2M16` `layerMerkleRoot`.
  pub fn execute_honest_trace(&self, input_activation: &[u8]) -> ExecutionTrace {
    self.execute_with_bit_flips(input_activation, &[])
  }

  /// Execute a tampered forward pass flipping `(layer_idx, byte_idx, bit_idx)` at the
  /// specified layers and propagating deterministically through all remaining layers.
  pub fn execute_with_bit_flips(
    &self,
    input_activation: &[u8],
    flips: &[(usize, usize, u8)],
  ) -> ExecutionTrace {
    let mut activations = Vec::with_capacity(self.num_layers + 1);
    let mut boundaries = Vec::with_capacity(self.num_layers + 1);

    let mut cur = input_activation.to_vec();
    boundaries.push(layer_digest_of_tensor(&cur));
    activations.push(cur.clone());

    for layer_idx in 0..self.num_layers {
      let mut next = self
        .exec_layer_bytes(layer_idx, &cur)
        .expect("activation dimension matches model");
      for &(target_layer, byte_idx, bit_idx) in flips {
        if target_layer == layer_idx {
          let b_pos = byte_idx % next.len();
          next[b_pos] ^= 1u8 << (bit_idx & 7);
        }
      }
      boundaries.push(layer_digest_of_tensor(&next));
      activations.push(next.clone());
      cur = next;
    }

    let root = layer_merkle_root(&boundaries);
    ExecutionTrace {
      num_layers: self.num_layers,
      hidden_dim: self.hidden_dim,
      activations,
      boundaries,
      layer_merkle_root: root,
    }
  }
}

impl ExecutionTrace {
  #[inline]
  pub fn input_hash(&self) -> Digest64 {
    self.boundaries[0]
  }

  #[inline]
  pub fn output_hash(&self) -> Digest64 {
    *self.boundaries.last().expect("non-empty boundaries")
  }

  #[inline]
  pub fn output_bytes(&self) -> &[u8] {
    self.activations.last().expect("non-empty activations")
  }
}
