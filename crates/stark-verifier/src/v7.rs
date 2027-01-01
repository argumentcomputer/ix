//! CPU-only Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512`) and `v7-zk`
//! (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts + `zk_seed.len() >= 32`)
//! verification helpers for standalone verifier isolation (zero CUDA linkage
//! under default features).

use aiur::trace::{
  TracePlan,
  stark::{
    V7Backend, V7Parameters, V7ZkBackend, WitnessField, decode_v7_batch_proof,
    decode_v7_zk_batch_proof,
  },
};
use ix_common::address::Address;
use multi_stark::{
  config::{ProofConfig, ProtocolVersion},
  expr::{ColRef, RowOffset, Source},
  graph::{ConstraintGraph, Node, NodeId},
  lookup::Lookup,
  p3_adapter::domain_blake2b::{Blake2bDomain, Commitment64, Digest64},
  p3_field::{
    BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
  },
  system::{Circuit, System, compute_vk_digest_v7},
  types::{
    CommitmentParameters, ExtVal5, FriParameters, GoldilocksBlake2b512V7Config,
    GoldilocksBlake2b512V7ZkConfig, V7_ZK_LEAF_SALT_BYTES, V7_ZK_RANDOMIZER_WIDTH, Val,
  },
};

/// `Ix 0.6.0` framing prefix for transparent Protocol `v7-128` (`F9 00 00 06`).
pub const V7_WIRE_HEADER: [u8; 4] = [0xF9, 0x00, 0x00, 0x06];

/// `Ix 0.6.0` framing prefix for hiding Protocol `v7-128-zk` (`F9 02 00 06`).
pub const V7_ZK_WIRE_HEADER: [u8; 4] = [0xF9, 0x02, 0x00, 0x06];

/// Entrypoint name of the Protocol `v7` in-circuit recursive aggregator.
pub const V7_AGGR_ENTRY: &str = "MultiStark::ix_aggr_v7";

/// Complete allowed-program and claim commitments, sixteen limbs apiece.
pub const V7_AGGR_WORDS: usize = 32;

/// Dense Protocol `v7` verifying-key layout version (`SystemDeserializeV7`),
/// distinct from Protocol `v6` (`7`).
pub const KEY_LAYOUT_VERSION_V7: u16 = 8;

/// Dense Protocol `v7-zk` verifying-key layout version (adds `fixed_outer_shape`,
/// `randomizer_width`, and `min_log_degree` for pure-Lean `v7-zk` verification).
pub const KEY_LAYOUT_VERSION_V7_ZK: u16 = 9;

/// Quintic extension degree for Protocol `v7` / `v7-zk` (`Fp[X]/(X^5 - 3)`).
pub const EXTENSION_DEGREE_V7: u16 = 5;

/// Wire FRI batching tag required by Protocol `v7` / `v7-zk` (`FriBatching::Tensor`).
pub const FRI_BATCHING_TENSOR_V7: u16 = 1;

/// Wire stage-1 pinning flag required by Protocol `v7` / `v7-zk`.
pub const STAGE_1_PINNING_REQUIRED_V7: u16 = 1;

/// Sentinel for `None` in the preprocessed-index trailer.
const NO_PREP_INDEX_V7: u16 = u16::MAX;

/// Protocol `v7` verification mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum V7Mode {
  /// Transparent `v7-128` (`F9 00`, `Fp^5` + `BLAKE2b-512`).
  Transparent,
  /// Zero-knowledge `v7-128-zk` (`F9 02`, `Fp^5` + `64 B` keyed `BLAKE2b-512`
  /// leaf salts + `W_R = 8` + `fixed_outer_shape = true`).
  Zk,
}

impl V7Mode {
  pub const fn wire_header(self) -> [u8; 4] {
    match self {
      Self::Transparent => V7_WIRE_HEADER,
      Self::Zk => V7_ZK_WIRE_HEADER,
    }
  }

  pub const fn is_zk(self) -> bool {
    matches!(self, Self::Zk)
  }

  pub const fn salt_bytes(self) -> usize {
    match self {
      Self::Transparent => 0,
      Self::Zk => V7_ZK_LEAF_SALT_BYTES,
    }
  }

  pub const fn label(self) -> &'static str {
    match self {
      Self::Transparent => "v7 (F9 00)",
      Self::Zk => "v7-zk (F9 02)",
    }
  }
}

/// Summary of a verified Protocol `v7` / `v7-zk` system and proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7VerifyReport {
  pub mode: V7Mode,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub params: V7Parameters,
  pub circuits: usize,
  pub shards: usize,
  pub proof_bytes: usize,
}

/// Decode a 64-byte `BLAKE2b-512` digest into 16 little-endian `u32` words
/// encoded as `u64` (matching `MultiStark` in-circuit `Digest64` limbs).
pub fn digest64_words(digest: &[u8; 64]) -> [u64; 16] {
  Address::from_bytes(*digest).packed_words()
}

/// Compute the canonical framed 64-byte `v7ClaimDigest64` over a sequence of
/// claim rows under `Blake2bDomain::V7Claim` (`"ix/v7/claim/dig\0"`):
/// `u64le(claims.len()) || concat_row (u64le(row.len()) || concat_v u64le(v))`.
///
/// Matches `whir_prover::v7_claim_digest_64_from_claims`,
/// `Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64`, and
/// `MultiStark.V7.PureVerifierV7.v7ClaimDigest64` bit-for-bit.
pub fn v7_claim_digest_64(claims: &[Vec<Val>]) -> [u8; 64] {
  let total_words: usize = claims.iter().map(Vec::len).sum();
  let mut bytes = Vec::with_capacity(8 * (1 + claims.len() + total_words));
  bytes.extend_from_slice(&(claims.len() as u64).to_le_bytes());
  for row in claims {
    bytes.extend_from_slice(&(row.len() as u64).to_le_bytes());
    for &v in row {
      bytes.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
    }
  }
  Blake2bDomain::V7Claim.hash_bytes(&bytes)
}

/// Compute the canonical framed 64-byte `v7ClaimDigest64` for a single claim
/// row `values` (`[values]`) under `Blake2bDomain::V7Claim`
/// (`"ix/v7/claim/dig\0"`):
/// `u64le(1) || u64le(values.len()) || concat_v u64le(v)`.
///
/// Matches `v7_claim_digest_64(&[values.to_vec()])` and
/// `whir_prover::v7_claim_digest_64_from_row` bit-for-bit.
pub fn hash_publics_v7(values: &[Val]) -> [u8; 64] {
  let mut bytes = Vec::with_capacity(8 * (2 + values.len()));
  bytes.extend_from_slice(&1u64.to_le_bytes());
  bytes.extend_from_slice(&(values.len() as u64).to_le_bytes());
  for &v in values {
    bytes.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
  }
  Blake2bDomain::V7Claim.hash_bytes(&bytes)
}

/// All of B2M16(bytes) in the public claim and advice-key word order.
pub fn b2m16_digest_words(bytes: &[u8]) -> [u64; 16] {
  Address::hash(bytes).packed_words()
}

/// 64-byte `B2M16` digest of dense Protocol `v7` verifying-key bytes.
pub fn v7_vk_b2m16_digest(vk_bytes: &[u8]) -> [u8; 64] {
  *Address::hash(vk_bytes).as_bytes()
}

/// Canonical 144-byte `B2M16` `allowed_blob` for `MultiStark::ix_aggr_v7`:
/// `B2M16(ixvm_v7_vk) || ixvm_entry_u64_le || B2M16(aggr_v7_vk) || aggr_entry_u64_le`.
pub fn v7_allowed_blob(
  ixvm_v7_vk: &[u8],
  ixvm_entry: u64,
  aggr_v7_vk: &[u8],
  aggr_entry: u64,
) -> Vec<u8> {
  let mut out = Vec::with_capacity(144);
  out.extend_from_slice(&v7_vk_b2m16_digest(ixvm_v7_vk));
  out.extend_from_slice(&ixvm_entry.to_le_bytes());
  out.extend_from_slice(&v7_vk_b2m16_digest(aggr_v7_vk));
  out.extend_from_slice(&aggr_entry.to_le_bytes());
  out
}

/// Public input arguments `[allowed_digest[0..16], out_claim_digest[0..16]]` for
/// `MultiStark::ix_aggr_v7`.
pub fn v7_aggr_args(allowed_blob: &[u8], out_claim_bytes: &[u8]) -> Vec<u64> {
  let mut args = Vec::with_capacity(V7_AGGR_WORDS);
  args.extend_from_slice(&b2m16_digest_words(allowed_blob));
  args.extend_from_slice(&b2m16_digest_words(out_claim_bytes));
  args
}

/// Canonical outer claim words `[1, ixvm_entry, B2M16(claim_bytes)]` for
/// a `kind = 0` leaf child.
pub fn v7_outer_claim_ixvm(ixvm_entry: u64, claim_bytes: &[u8]) -> Vec<u64> {
  let mut out = Vec::with_capacity(18);
  out.push(1);
  out.push(ixvm_entry);
  out.extend_from_slice(&b2m16_digest_words(claim_bytes));
  out
}

/// Canonical outer claim words `[1, aggr_entry, B2M16(allowed_blob),
/// B2M16(out_claim_bytes)]` for a `kind = 1` recursive aggregator child.
pub fn v7_outer_claim_aggr(
  aggr_entry: u64,
  allowed_blob: &[u8],
  out_claim_bytes: &[u8],
) -> Vec<u64> {
  let mut out = Vec::with_capacity(2 + V7_AGGR_WORDS);
  out.push(1);
  out.push(aggr_entry);
  out.extend_from_slice(&b2m16_digest_words(allowed_blob));
  out.extend_from_slice(&b2m16_digest_words(out_claim_bytes));
  out
}

/// Bincode fixed-int little-endian `Vec<Vec<u64>>` serialized claims for
/// `MultiStark::ix_aggr_v7` channel 2.
pub fn v7_aggr_claims_bytes(claims: &[&[u64]]) -> Vec<u8> {
  let mut out = Vec::new();
  out.extend_from_slice(&(claims.len() as u64).to_le_bytes());
  for claim in claims {
    out.extend_from_slice(&(claim.len() as u64).to_le_bytes());
    for &w in *claim {
      out.extend_from_slice(&w.to_le_bytes());
    }
  }
  out
}

// ════════════════════════════════════════════════════════════════════════════
// Dense Protocol v7 / v7-zk Verifying-Key Codec (layout versions 8 & 9)
// Mirror of `MultiStark/MultiStark/Modules/V7/SystemDeserializeV7.lean`
// ════════════════════════════════════════════════════════════════════════════

fn v7_push_u8(
  buf: &mut Vec<u8>,
  v: usize,
  ctx: &str,
  field: &str,
) -> Result<(), String> {
  let v = u8::try_from(v)
    .map_err(|_| format!("{ctx}: {field}={v} exceeds u8::MAX"))?;
  buf.push(v);
  Ok(())
}

fn v7_push_u16(
  buf: &mut Vec<u8>,
  v: usize,
  ctx: &str,
  field: &str,
) -> Result<(), String> {
  let v = u16::try_from(v)
    .map_err(|_| format!("{ctx}: {field}={v} exceeds u16::MAX"))?;
  buf.extend_from_slice(&v.to_le_bytes());
  Ok(())
}

fn v7_push_u32(
  buf: &mut Vec<u8>,
  v: usize,
  ctx: &str,
  field: &str,
) -> Result<(), String> {
  let v = u32::try_from(v)
    .map_err(|_| format!("{ctx}: {field}={v} exceeds u32::MAX"))?;
  buf.extend_from_slice(&v.to_le_bytes());
  Ok(())
}

fn v7_push_node_id(
  buf: &mut Vec<u8>,
  id: NodeId,
  ctx: &str,
  field: &str,
) -> Result<(), String> {
  let id_u16 = u16::try_from(id.0)
    .map_err(|_| format!("{ctx}: {field} NodeId={} exceeds u16::MAX", id.0))?;
  buf.extend_from_slice(&id_u16.to_le_bytes());
  Ok(())
}

fn v7_push_node(
  buf: &mut Vec<u8>,
  node: &Node<Val>,
  ctx: &str,
) -> Result<(), String> {
  match node {
    Node::Const(c) => {
      let v = c.as_canonical_u64();
      if let Ok(small) = u16::try_from(v) {
        buf.push(0);
        buf.extend_from_slice(&small.to_le_bytes());
      } else {
        buf.push(1);
        buf.extend_from_slice(&v.to_le_bytes());
      }
      Ok(())
    },
    Node::Var(col) => {
      let source = match col.source {
        Source::Preprocessed => 0u8,
        Source::Main => 1,
        Source::Stage2 => 2,
      };
      let offset = match col.offset {
        RowOffset::Current => 0u8,
        RowOffset::Next => 1,
      };
      buf.push(10 + 2 * source + offset);
      let index = u16::try_from(col.index).map_err(|_| {
        format!("{ctx}: col.index={} exceeds u16::MAX", col.index)
      })?;
      buf.extend_from_slice(&index.to_le_bytes());
      Ok(())
    },
    Node::Public(i) => {
      buf.push(2);
      let idx = u8::try_from(*i)
        .map_err(|_| format!("{ctx}: public_index={i} exceeds u8::MAX"))?;
      buf.push(idx);
      Ok(())
    },
    Node::IsFirstRow => {
      buf.push(3);
      Ok(())
    },
    Node::IsLastRow => {
      buf.push(4);
      Ok(())
    },
    Node::IsTransition => {
      buf.push(5);
      Ok(())
    },
    Node::Add(a, b) => {
      buf.push(6);
      v7_push_node_id(buf, *a, ctx, "Add.lhs")?;
      v7_push_node_id(buf, *b, ctx, "Add.rhs")
    },
    Node::Sub(a, b) => {
      buf.push(7);
      v7_push_node_id(buf, *a, ctx, "Sub.lhs")?;
      v7_push_node_id(buf, *b, ctx, "Sub.rhs")
    },
    Node::Mul(a, b) => {
      buf.push(8);
      v7_push_node_id(buf, *a, ctx, "Mul.lhs")?;
      v7_push_node_id(buf, *b, ctx, "Mul.rhs")
    },
    Node::Neg(a) => {
      buf.push(9);
      v7_push_node_id(buf, *a, ctx, "Neg")
    },
  }
}

fn v7_encode_circuit(
  buf: &mut Vec<u8>,
  circuit: &Circuit<Val>,
  ctx: &str,
) -> Result<(), String> {
  let g = &circuit.graph;
  v7_push_u16(buf, circuit.main_width, ctx, "main_width")?;
  v7_push_u16(buf, circuit.preprocessed_width, ctx, "preprocessed_width")?;
  v7_push_u32(buf, circuit.preprocessed_height, ctx, "preprocessed_height")?;
  v7_push_u16(buf, circuit.max_constraint_degree, ctx, "max_constraint_degree")?;
  v7_push_u8(buf, circuit.lookup_group_size, ctx, "lookup_group_size")?;
  v7_push_u16(buf, g.nodes.len(), ctx, "nodes.len")?;
  v7_push_u16(buf, g.lookup_prefix_len, ctx, "lookup_prefix_len")?;
  for node in &g.nodes {
    v7_push_node(buf, node, ctx)?;
  }
  v7_push_u16(buf, g.zeros.len(), ctx, "zeros.len")?;
  for &z in &g.zeros {
    v7_push_node_id(buf, z, ctx, "zeros")?;
  }
  v7_push_u16(buf, g.lookups.len(), ctx, "lookups.len")?;
  for l in &g.lookups {
    v7_push_node_id(buf, l.multiplicity, ctx, "lookup.multiplicity")?;
    v7_push_u16(buf, l.args.len(), ctx, "lookup.args.len")?;
    for &a in &l.args {
      v7_push_node_id(buf, a, ctx, "lookup.arg")?;
    }
  }
  Ok(())
}

fn v7_encode_trailer(
  buf: &mut Vec<u8>,
  preprocessed_commit: &Option<Commitment64>,
  preprocessed_indices: &[Option<usize>],
) -> Result<(), String> {
  match preprocessed_commit {
    None => buf.push(0),
    Some(cap) => {
      buf.push(1);
      v7_push_u16(buf, cap.roots().len(), "v7 vk trailer", "cap_roots")?;
      for digest in cap.roots() {
        for word in digest {
          buf.extend_from_slice(&word.to_le_bytes());
        }
      }
    },
  }
  for (ci, idx) in preprocessed_indices.iter().enumerate() {
    match idx {
      None => buf.extend_from_slice(&NO_PREP_INDEX_V7.to_le_bytes()),
      Some(i) => {
        let v = u16::try_from(*i).map_err(|_| {
          format!("circuit[{ci}]: preprocessed_index={i} exceeds u16::MAX")
        })?;
        if v == NO_PREP_INDEX_V7 {
          return Err(format!(
            "circuit[{ci}]: preprocessed_index={v} collides with sentinel"
          ));
        }
        buf.extend_from_slice(&v.to_le_bytes());
      },
    }
  }
  Ok(())
}

/// Serialize a transparent Protocol `v7` verifying key
/// (`System<GoldilocksBlake2b512V7Config>`) into dense layout version `8`,
/// matching `MultiStark/MultiStark/Modules/V7/SystemDeserializeV7.lean`
/// bit-for-bit.
pub fn v7_vk_to_bytes(
  system: &System<GoldilocksBlake2b512V7Config>,
  params: V7Parameters,
) -> Result<Vec<u8>, String> {
  if system.config.protocol_version() != ProtocolVersion::V7 {
    return Err("v7_vk_to_bytes requires ProtocolVersion::V7".into());
  }
  if !system.config.stage_1_pinning() {
    return Err("v7_vk_to_bytes requires stage_1_pinning = true".into());
  }
  let cp = params.commitment();
  let fp = params.fri();
  let mut buf = Vec::new();
  v7_push_u16(&mut buf, usize::from(KEY_LAYOUT_VERSION_V7), "v7 vk", "version")?;
  v7_push_u16(&mut buf, usize::from(EXTENSION_DEGREE_V7), "v7 vk", "ext_deg")?;
  v7_push_u16(&mut buf, usize::from(FRI_BATCHING_TENSOR_V7), "v7 vk", "fri_batching")?;
  buf.extend_from_slice(&system.vk_digest_64);
  for (v, name) in [
    (cp.log_blowup, "log_blowup"),
    (cp.cap_height, "cap_height"),
    (fp.log_final_poly_len, "log_final_poly_len"),
    (fp.max_log_arity, "max_log_arity"),
    (fp.num_queries, "num_queries"),
    (fp.commit_proof_of_work_bits, "commit_pow_bits"),
    (fp.query_proof_of_work_bits, "query_pow_bits"),
    (usize::from(STAGE_1_PINNING_REQUIRED_V7), "stage_1_pinning"),
    (system.circuits.len(), "circuit_count"),
  ] {
    v7_push_u16(&mut buf, v, "v7 vk header", name)?;
  }
  for (ci, circuit) in system.circuits.iter().enumerate() {
    v7_encode_circuit(&mut buf, circuit, &format!("v7 circuit[{ci}]"))?;
  }
  v7_encode_trailer(
    &mut buf,
    &system.preprocessed_commit,
    &system.preprocessed_indices,
  )?;
  Ok(buf)
}

/// Serialize a hiding Protocol `v7-zk` verifying key
/// (`System<GoldilocksBlake2b512V7ZkConfig>`) into dense layout version `9`
/// for pure-Lean `v7-zk` verification (`Ix.Cli.PureStarkVerifier`).
pub fn v7_zk_vk_to_bytes(
  system: &System<GoldilocksBlake2b512V7ZkConfig>,
  params: V7Parameters,
) -> Result<Vec<u8>, String> {
  if system.config.protocol_version() != ProtocolVersion::V7Zk {
    return Err("v7_zk_vk_to_bytes requires ProtocolVersion::V7Zk".into());
  }
  if !system.config.stage_1_pinning() {
    return Err("v7_zk_vk_to_bytes requires stage_1_pinning = true".into());
  }
  let cp = params.commitment();
  let fp = params.fri();
  let mut buf = Vec::new();
  v7_push_u16(&mut buf, usize::from(KEY_LAYOUT_VERSION_V7_ZK), "v7-zk vk", "version")?;
  v7_push_u16(&mut buf, usize::from(EXTENSION_DEGREE_V7), "v7-zk vk", "ext_deg")?;
  v7_push_u16(&mut buf, usize::from(FRI_BATCHING_TENSOR_V7), "v7-zk vk", "fri_batching")?;
  buf.extend_from_slice(&system.vk_digest_64);
  for (v, name) in [
    (cp.log_blowup, "log_blowup"),
    (cp.cap_height, "cap_height"),
    (fp.log_final_poly_len, "log_final_poly_len"),
    (fp.max_log_arity, "max_log_arity"),
    (fp.num_queries, "num_queries"),
    (fp.commit_proof_of_work_bits, "commit_pow_bits"),
    (fp.query_proof_of_work_bits, "query_pow_bits"),
    (usize::from(STAGE_1_PINNING_REQUIRED_V7), "stage_1_pinning"),
    (usize::from(system.config.fixed_outer_shape()), "fixed_outer_shape"),
    (system.config.zk_randomizer_width(), "randomizer_width"),
    (system.config.min_log_degree(), "min_log_degree"),
    (system.circuits.len(), "circuit_count"),
  ] {
    v7_push_u16(&mut buf, v, "v7-zk vk header", name)?;
  }
  for (ci, circuit) in system.circuits.iter().enumerate() {
    v7_encode_circuit(&mut buf, circuit, &format!("v7-zk circuit[{ci}]"))?;
  }
  v7_encode_trailer(
    &mut buf,
    &system.preprocessed_commit,
    &system.preprocessed_indices,
  )?;
  Ok(buf)
}

struct V7Cursor<'a> {
  buf: &'a [u8],
  pos: usize,
}

impl<'a> V7Cursor<'a> {
  fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    let end = self.pos.checked_add(n).ok_or("v7 vk length overflow")?;
    if end > self.buf.len() {
      return Err(format!("v7 vk eof: need {n} at {}", self.pos));
    }
    let slice = &self.buf[self.pos..end];
    self.pos = end;
    Ok(slice)
  }

  fn u8(&mut self) -> Result<u8, String> {
    Ok(self.take(1)?[0])
  }

  fn u16(&mut self) -> Result<u16, String> {
    Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
  }

  fn u32_usize(&mut self) -> Result<usize, String> {
    Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
  }

  fn u64(&mut self) -> Result<u64, String> {
    Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
  }

  fn node_id(&mut self) -> Result<NodeId, String> {
    Ok(NodeId(u32::from(self.u16()?)))
  }

  fn done(&self) -> Result<(), String> {
    if self.pos != self.buf.len() {
      return Err(format!(
        "v7 vk trailing bytes: consumed {} of {}",
        self.pos,
        self.buf.len()
      ));
    }
    Ok(())
  }
}

fn v7_decode_node(r: &mut V7Cursor<'_>) -> Result<Node<Val>, String> {
  Ok(match r.u8()? {
    0 => Node::Const(Val::from_u16(r.u16()?)),
    1 => {
      let raw = r.u64()?;
      if u16::try_from(raw).is_ok() {
        return Err(format!("v7 vk: non-canonical ConstBig {raw}"));
      }
      if raw >= Val::ORDER_U64 {
        return Err(format!("v7 vk: non-canonical Goldilocks {raw}"));
      }
      Node::Const(Val::from_u64(raw))
    },
    2 => Node::Public(u32::from(r.u8()?)),
    3 => Node::IsFirstRow,
    4 => Node::IsLastRow,
    5 => Node::IsTransition,
    6 => Node::Add(r.node_id()?, r.node_id()?),
    7 => Node::Sub(r.node_id()?, r.node_id()?),
    8 => Node::Mul(r.node_id()?, r.node_id()?),
    9 => Node::Neg(r.node_id()?),
    t @ 10..=15 => {
      let v = t - 10;
      let source = match v / 2 {
        0 => Source::Preprocessed,
        1 => Source::Main,
        _ => Source::Stage2,
      };
      let offset = if v % 2 == 0 { RowOffset::Current } else { RowOffset::Next };
      let index = u32::from(r.u16()?);
      Node::Var(ColRef { source, offset, index })
    },
    other => return Err(format!("v7 vk: invalid node tag {other}")),
  })
}

fn v7_recompute_degrees(nodes: &[Node<Val>]) -> Result<Vec<u32>, String> {
  let mut degrees = Vec::with_capacity(nodes.len());
  for (i, node) in nodes.iter().enumerate() {
    let prior = |id: NodeId| -> Result<u32, String> {
      let idx = id.0 as usize;
      if idx < i {
        Ok(degrees[idx])
      } else {
        Err(format!("v7 vk: node {i} references forward child {idx}"))
      }
    };
    let d = match *node {
      Node::Const(_) | Node::Public(_) | Node::IsTransition => 0,
      Node::Var(_) | Node::IsFirstRow | Node::IsLastRow => 1,
      Node::Add(a, b) | Node::Sub(a, b) => prior(a)?.max(prior(b)?),
      Node::Mul(a, b) => prior(a)?
        .checked_add(prior(b)?)
        .ok_or("v7 vk: degree overflow")?,
      Node::Neg(a) => prior(a)?,
    };
    degrees.push(d);
  }
  Ok(degrees)
}

fn v7_decode_circuit(r: &mut V7Cursor<'_>) -> Result<Circuit<Val>, String> {
  let main_width = usize::from(r.u16()?);
  if main_width == 0 {
    return Err("v7 vk: main_width must be positive".into());
  }
  let preprocessed_width = usize::from(r.u16()?);
  let preprocessed_height = r.u32_usize()?;
  if (preprocessed_width == 0) != (preprocessed_height == 0) {
    return Err("v7 vk: preprocessed width/height mismatch".into());
  }
  if preprocessed_height != 0 && !preprocessed_height.is_power_of_two() {
    return Err("v7 vk: preprocessed_height not power of two".into());
  }
  let max_constraint_degree = usize::from(r.u16()?);
  let lookup_group_size = usize::from(r.u8()?);
  if !(1..=multi_stark::lookup::MAX_LOOKUP_GROUP).contains(&lookup_group_size) {
    return Err(format!("v7 vk: invalid lookup_group_size {lookup_group_size}"));
  }
  let node_count = usize::from(r.u16()?);
  let lookup_prefix_len = usize::from(r.u16()?);
  if lookup_prefix_len > node_count {
    return Err("v7 vk: lookup_prefix_len exceeds node_count".into());
  }
  let mut nodes = Vec::with_capacity(node_count);
  for _ in 0..node_count {
    nodes.push(v7_decode_node(r)?);
  }
  let zero_count = usize::from(r.u16()?);
  let mut zeros = Vec::with_capacity(zero_count);
  for _ in 0..zero_count {
    zeros.push(r.node_id()?);
  }
  let lookup_count = usize::from(r.u16()?);
  let mut lookups = Vec::with_capacity(lookup_count);
  for _ in 0..lookup_count {
    let multiplicity = r.node_id()?;
    let arg_count = usize::from(r.u16()?);
    let mut args = Vec::with_capacity(arg_count);
    for _ in 0..arg_count {
      args.push(r.node_id()?);
    }
    lookups.push(Lookup { multiplicity, args });
  }
  let degrees = v7_recompute_degrees(&nodes)?;
  let ext_degree = <ExtVal5 as BasedVectorSpace<Val>>::DIMENSION;
  let num_lookups = lookups.len();
  let stage_2_width =
    multi_stark::lookup::stage2_width(num_lookups, lookup_group_size, ext_degree);
  let num_publics = multi_stark::lookup::num_publics(ext_degree);
  for node in &nodes {
    match *node {
      Node::Public(idx) if (idx as usize) >= num_publics => {
        return Err(format!("v7 vk: public index {idx} >= {num_publics}"));
      },
      Node::Var(col) => {
        let w = match col.source {
          Source::Preprocessed => preprocessed_width,
          Source::Main => main_width,
          Source::Stage2 => stage_2_width,
        };
        if (col.index as usize) >= w {
          return Err(format!("v7 vk: {:?} col {} >= {w}", col.source, col.index));
        }
      },
      _ => {},
    }
  }
  let mut user_max_degree = 0u32;
  for &z in &zeros {
    let idx = z.0 as usize;
    if idx >= nodes.len() {
      return Err("v7 vk: zero root out of bounds".into());
    }
    user_max_degree = user_max_degree.max(degrees[idx]);
  }
  for l in &lookups {
    for id in std::iter::once(l.multiplicity).chain(l.args.iter().copied()) {
      if (id.0 as usize) >= lookup_prefix_len {
        return Err("v7 vk: lookup node outside lookup_prefix_len".into());
      }
      // Every referenced degree is bounded by the combined wire degree
      // (u16). With a u8 group size this also keeps logup_max_degree's
      // intermediate sums and products of degree multiples in u32.
      if degrees[id.index()] as usize > max_constraint_degree {
        return Err("v7 vk: lookup exceeds declared constraint degree".into());
      }
    }
  }
  // Enforce the compiler context for the whole prefix, including
  // unused nodes that a check of reachable dependencies would miss.
  stark_key::check_compiler_contexts(&nodes, &zeros, lookup_prefix_len)?;
  let constraint_count = zero_count
    + multi_stark::lookup::logup_constraint_count(
      num_lookups,
      lookup_group_size,
      ext_degree,
    );
  let graph = ConstraintGraph {
    nodes,
    degrees,
    zeros,
    lookups,
    lookup_prefix_len,
    max_constraint_degree: user_max_degree,
  };
  let combined = user_max_degree.max(multi_stark::lookup::logup_max_degree(
    &graph,
    lookup_group_size,
  ));
  if combined as usize != max_constraint_degree {
    return Err("v7 vk: inconsistent max_constraint_degree".into());
  }
  Ok(Circuit {
    graph,
    main_width,
    preprocessed: None,
    preprocessed_width,
    preprocessed_height,
    num_lookups,
    stage_2_width,
    num_publics,
    lookup_group_size,
    constraint_count,
    max_constraint_degree,
  })
}

/// Decode a dense Protocol `v7` verifying key (layout version `8`), verifying
/// header tags, `vk_digest_64`, circuit graph invariants, and (when
/// `enforce_cdhz25_floor` is `true`) the 128-bit PQ `CDHZ25` floor.
pub fn v7_vk_from_bytes_with_floor(
  bytes: &[u8],
  enforce_cdhz25_floor: bool,
) -> Result<(System<GoldilocksBlake2b512V7Config>, V7Parameters), String> {
  decode_dense_v7(
    bytes,
    V7Mode::Transparent,
    enforce_cdhz25_floor,
    |_, cp, fp| Ok(GoldilocksBlake2b512V7Config::new(cp, fp)),
  )
}

/// Decode a layout-9 key under the production FRI admission checks. Rebuild
/// the hiding challenger from the wire width and require the encoded shape
/// and minimum height to match the actual configuration.
pub fn v7_zk_vk_from_bytes(
  bytes: &[u8],
) -> Result<(System<GoldilocksBlake2b512V7ZkConfig>, V7Parameters), String> {
  decode_dense_v7(bytes, V7Mode::Zk, true, |r, cp, fp| {
    let fixed = r.u16()?;
    let width = usize::from(r.u16()?);
    let min_degree = usize::from(r.u16()?);
    if fixed != 1 || width < V7_ZK_RANDOMIZER_WIDTH {
      return Err("v7-zk vk: invalid fixed shape or randomizer width".into());
    }
    let config = GoldilocksBlake2b512V7ZkConfig::with_randomizer_width(cp, fp, width);
    if !config.fixed_outer_shape() || config.min_log_degree() != min_degree {
      return Err("v7-zk vk: inconsistent hiding configuration".into());
    }
    Ok(config)
  })
}

fn decode_dense_v7<SC: ProofConfig>(
  bytes: &[u8],
  mode: V7Mode,
  enforce_cdhz25_floor: bool,
  make_config: impl FnOnce(
    &mut V7Cursor<'_>,
    CommitmentParameters,
    FriParameters,
  ) -> Result<SC, String>,
) -> Result<(System<SC>, V7Parameters), String>
where
  SC::Pcs: multi_stark::traits::Pcs<F = Val, Commitment = Commitment64>,
{
  let (layout, domain) = match mode {
    V7Mode::Transparent => (KEY_LAYOUT_VERSION_V7, Blake2bDomain::V7VerifyingKey),
    V7Mode::Zk => (KEY_LAYOUT_VERSION_V7_ZK, Blake2bDomain::V7ZkVerifyingKey),
  };
  let mut r = V7Cursor { buf: bytes, pos: 0 };
  let version = r.u16()?;
  if version != layout {
    return Err(format!(
      "v7 vk: unsupported layout version {version} (expected {layout})"
    ));
  }
  let ext_deg = r.u16()?;
  if ext_deg != EXTENSION_DEGREE_V7 {
    return Err(format!(
      "v7 vk: unsupported extension degree {ext_deg} (expected {EXTENSION_DEGREE_V7})"
    ));
  }
  let fri_batching = r.u16()?;
  if fri_batching != FRI_BATCHING_TENSOR_V7 {
    return Err(format!(
      "v7 vk: unsupported fri_batching {fri_batching} (expected {FRI_BATCHING_TENSOR_V7})"
    ));
  }
  let mut vk_digest_64 = [0u8; 64];
  vk_digest_64.copy_from_slice(r.take(64)?);
  let cp = CommitmentParameters {
    log_blowup: usize::from(r.u16()?),
    cap_height: usize::from(r.u16()?),
  };
  let fp = FriParameters {
    log_final_poly_len: usize::from(r.u16()?),
    max_log_arity: usize::from(r.u16()?),
    num_queries: usize::from(r.u16()?),
    commit_proof_of_work_bits: usize::from(r.u16()?),
    query_proof_of_work_bits: usize::from(r.u16()?),
  };
  let pinning = r.u16()?;
  if pinning != STAGE_1_PINNING_REQUIRED_V7 {
    return Err(format!("v7 vk: stage_1_pinning must be 1 (got {pinning})"));
  }
  if cp.cap_height != 0 {
    return Err(format!("v7 vk: cap_height must be 0 (got {})", cp.cap_height));
  }
  let params = V7Parameters {
    log_blowup: cp.log_blowup,
    num_queries: fp.num_queries,
    commit_proof_of_work_bits: fp.commit_proof_of_work_bits,
    query_proof_of_work_bits: fp.query_proof_of_work_bits,
    max_log_arity: fp.max_log_arity,
    log_final_poly_len: fp.log_final_poly_len,
  };
  if enforce_cdhz25_floor {
    params.check()?;
  } else if cp.log_blowup == 0 || cp.log_blowup > Val::TWO_ADICITY {
    return Err(format!("v7 vk: invalid log_blowup {}", cp.log_blowup));
  }
  let config = make_config(&mut r, cp, fp)?;
  let n_circuits = usize::from(r.u16()?);
  if n_circuits == 0 {
    return Err("v7 vk: circuit_count must be positive".into());
  }
  let mut circuits = Vec::with_capacity(n_circuits);
  for _ in 0..n_circuits {
    let circuit = v7_decode_circuit(&mut r)?;
    let degree = circuit.quotient_degree_for(mode.is_zk());
    if degree > config.max_quotient_degree() {
      return Err("v7 vk: quotient degree exceeds blowup".into());
    }
    // IsTransition contributes zero to the formal degree multiple but
    // has true polynomial degree one at every trace height.
    circuit
      .graph
      .quotient_fits(degree, circuit.lookup_group_size, Val::TWO_ADICITY)
      .map_err(|k| format!("v7 vk: quotient does not fit at log height {k}"))?;
    circuits.push(circuit);
  }
  let computed = compute_vk_digest_v7::<Val, ExtVal5>(&circuits, domain);
  if computed != vk_digest_64 {
    return Err("v7 vk: vk_digest_64 mismatch".into());
  }
  let preprocessed_commit = match r.u8()? {
    0 => None,
    1 => {
      let cap_len = usize::from(r.u16()?);
      if cap_len != 1 {
        return Err(format!("v7 vk: preprocessed cap_len must be 1 (got {cap_len})"));
      }
      let mut roots = Vec::with_capacity(cap_len);
      for _ in 0..cap_len {
        let mut d: Digest64 = [0u64; 8];
        for slot in &mut d {
          *slot = r.u64()?;
        }
        roots.push(d);
      }
      Some(Commitment64::new(roots))
    },
    tag => return Err(format!("v7 vk: invalid preprocessed flag {tag}")),
  };
  let mut preprocessed_indices = Vec::with_capacity(n_circuits);
  let mut next_prep = 0usize;
  for (ci, c) in circuits.iter().enumerate() {
    let raw_idx = r.u16()?;
    if raw_idx == NO_PREP_INDEX_V7 {
      if c.preprocessed_height != 0 {
        return Err(format!("v7 vk: circuit[{ci}] missing preprocessed index"));
      }
      preprocessed_indices.push(None);
    } else {
      if preprocessed_commit.is_none() || c.preprocessed_height == 0 {
        return Err(format!("v7 vk: unexpected preprocessed index on circuit[{ci}]"));
      }
      let idx = usize::from(raw_idx);
      if idx != next_prep {
        return Err(format!("v7 vk: non-sequential preprocessed index {idx}"));
      }
      next_prep += 1;
      preprocessed_indices.push(Some(idx));
    }
  }
  if preprocessed_commit.is_some() && next_prep == 0 {
    return Err("v7 vk: preprocessed commit present with zero preprocessed circuits".into());
  }
  r.done()?;
  let mut vk_digest = [0u8; 32];
  vk_digest.copy_from_slice(&vk_digest_64[..32]);
  let system = System {
    config,
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64,
  };
  system.check_well_formed().map_err(|e| e.to_string())?;
  Ok((system, params))
}

/// Decode a dense Protocol `v7` verifying key (layout version `8`) enforcing
/// the 128-bit PQ `CDHZ25` parameter floor.
pub fn v7_vk_from_bytes(
  bytes: &[u8],
) -> Result<(System<GoldilocksBlake2b512V7Config>, V7Parameters), String> {
  v7_vk_from_bytes_with_floor(bytes, true)
}

/// Decode a dense Protocol `v7` verifying key without enforcing the `CDHZ25`
/// query/PoW floor (for below-floor unit tests only).
#[doc(hidden)]
pub fn v7_vk_from_bytes_unchecked(
  bytes: &[u8],
) -> Result<(System<GoldilocksBlake2b512V7Config>, V7Parameters), String> {
  v7_vk_from_bytes_with_floor(bytes, false)
}

/// Verify canonical serialized Protocol `v7` (`F9 00`) batch-proof bytes on CPU
/// against a trusted [`TracePlan`] and production `CDHZ25` [`V7Parameters`].
pub fn verify_v7_proof_bytes<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  params: V7Parameters,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let backend = V7Backend::for_verification(plan, params)?;
  verify_v7_with_backend(&backend, entry, args, output, proof_bytes)
}

/// Verify canonical serialized Protocol `v7-zk` (`F9 02`) batch-proof bytes on
/// CPU against a trusted [`TracePlan`] and production `CDHZ25` [`V7Parameters`].
pub fn verify_v7_zk_proof_bytes<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  params: V7Parameters,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let backend = V7ZkBackend::for_verification(plan, params)?;
  verify_v7_zk_with_backend(&backend, entry, args, output, proof_bytes)
}

/// Verify canonical serialized Protocol `v7` batch-proof bytes against an
/// already-constructed [`V7Backend`].
pub fn verify_v7_with_backend<B: WitnessField>(
  backend: &V7Backend<'_, '_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let proof = decode_v7_batch_proof(proof_bytes)
    .map_err(|e| format!("v7 proof decode failed: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != proof_bytes {
    return Err("noncanonical or trailing v7 proof bytes".into());
  }
  backend.verify(entry, args, output, &proof)?;
  let claim_vals = backend.claim(entry, args, output)?;
  Ok(V7VerifyReport {
    mode: V7Mode::Transparent,
    vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
    params: backend.parameters(),
    circuits: backend.system().circuits.len(),
    shards: proof.proofs.len(),
    proof_bytes: proof_bytes.len(),
  })
}

/// Verify canonical serialized Protocol `v7-zk` batch-proof bytes against an
/// already-constructed [`V7ZkBackend`].
pub fn verify_v7_zk_with_backend<B: WitnessField>(
  backend: &V7ZkBackend<'_, '_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let proof = decode_v7_zk_batch_proof(proof_bytes)
    .map_err(|e| format!("v7-zk proof decode failed: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != proof_bytes {
    return Err("noncanonical or trailing v7-zk proof bytes".into());
  }
  backend.verify(entry, args, output, &proof)?;
  let claim_vals = backend.claim(entry, args, output)?;
  Ok(V7VerifyReport {
    mode: V7Mode::Zk,
    vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
    params: backend.parameters(),
    circuits: backend.system().circuits.len(),
    shards: proof.proofs.len(),
    proof_bytes: proof_bytes.len(),
  })
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    bytecode::{
      Binary, Entry, Function, Instruction, Program as RawProgram, Type,
      VERSION,
    },
    trace::{
      Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
      PopulationStep, TraceArtifact,
    },
    value::IoType,
  };
  use multi_stark::p3_field::PrimeCharacteristicRing;

  #[test]
  fn v7_public_claims_bind_both_full_addresses() {
    let allowed = v7_allowed_blob(b"leaf", 7, b"aggr", 11);
    let claim = b"public claim";
    let leaf = v7_outer_claim_ixvm(7, claim);
    let root = v7_outer_claim_aggr(11, &allowed, claim);
    assert_eq!(&leaf[..2], &[1, 7]);
    assert_eq!(&root[..2], &[1, 11]);
    assert_eq!(&root[2..], v7_aggr_args(&allowed, claim));
    for (row, expected) in [
      (&leaf, vec![claim.as_slice()]),
      (&root, vec![allowed.as_slice(), claim.as_slice()]),
    ] {
      let bytes = v7_aggr_claims_bytes(&[row]);
      assert_eq!(bytes.len(), 32 + expected.len() * 128);
      assert_eq!(&bytes[..8], &1u64.to_le_bytes());
      assert_eq!(&bytes[8..16], &(row.len() as u64).to_le_bytes());
      for (addr, limbs) in expected.iter().zip(bytes[32..].chunks_exact(128)) {
        // Decode the actual wire bytes independently of the packer.
        let digest = Address::hash(addr);
        for (word, raw) in
          limbs.chunks_exact(8).zip(digest.as_bytes().chunks_exact(4))
        {
          assert_eq!(&word[..4], raw);
          assert_eq!(&word[4..], &[0; 4]);
        }
      }
    }
  }

  fn synthetic_v7_program() -> (aiur::bytecode::CheckedProgram, TraceArtifact) {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "square_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Binary {
            dest: 1,
            operator: Binary::Mul,
            left: 0,
            right: 0,
          },
          Instruction::Literal { dest: 2, value: 1 },
          Instruction::Binary {
            dest: 3,
            operator: Binary::Add,
            left: 1,
            right: 2,
          },
          Instruction::Ret { value: vec![3] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "square_plus_one".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    // Constraint: col1 = col0 * col0, col2 = 1, col3 = col1 + col2
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(1),
      Polynomial::Mul(Box::new([Polynomial::Var(0), Polynomial::Var(0)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([Polynomial::Var(2), Polynomial::Var(4)]));
    let c3 = Polynomial::Sub(Box::new([
      Polynomial::Var(3),
      Polynomial::Add(Box::new([Polynomial::Var(1), Polynomial::Var(2)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "square_plus_one".into(),
        width: 5,
        activation: 4,
        inputs: vec![0],
        output: vec![Polynomial::Var(3)],
        constraints: vec![c1, c2, c3],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "square_plus_one".into(),
        chip: "square_plus_one".into(),
        witnesses: 4,
        inputs: vec![0],
        output: vec![3],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![1],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(0),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![2],
              values: vec![Polynomial::Const(1)],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![3],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(1),
                Polynomial::Var(2),
              ]))],
            },
          },
        ],
        writes: (0..4)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let mut checked = raw.check().expect("check");
    checked.track_depth(&trace).expect("track_depth");
    (checked, trace)
  }

  #[test]
  fn verify_v7_and_v7_zk_bytes_roundtrip_and_reject_tamper() {
    let (program, trace) = synthetic_v7_program();
    let plan = TracePlan::new(&program, trace).expect("plan");
    let record = program.execute("square_plus_one", vec![7]).expect("exec");
    assert_eq!(record.output, vec![50]);

    let params = V7Parameters {
      log_blowup: 3,
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // 1. Transparent Protocol v7 (F9 00)
    let v7 = V7Backend::new_below_floor(&plan, params).expect("v7");
    let w7 = v7.generate(&record, "square_plus_one", &[7]).expect("w7");
    let p7 = v7.prove("square_plus_one", &[7], &[50], w7).expect("p7");
    let b7 = p7.to_bytes().expect("b7");
    let rep7 =
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7)
        .expect("verify v7");
    assert_eq!(rep7.mode, V7Mode::Transparent);
    assert_eq!(rep7.mode.wire_header(), V7_WIRE_HEADER);
    assert_eq!(rep7.mode.salt_bytes(), 0);
    assert_eq!(rep7.shards, 1);
    assert_eq!(rep7.proof_bytes, b7.len());
    assert_eq!(digest64_words(&rep7.vk_digest_64).len(), 16);
    let mut expected_single = Vec::with_capacity(24);
    expected_single.extend_from_slice(&1u64.to_le_bytes());
    expected_single.extend_from_slice(&1u64.to_le_bytes());
    expected_single.extend_from_slice(&7u64.to_le_bytes());
    assert_eq!(
      hash_publics_v7(&[Val::from_u64(7)]),
      Blake2bDomain::V7Claim.hash_bytes(&expected_single)
    );
    assert_eq!(
      hash_publics_v7(&[Val::from_u64(7)]),
      v7_claim_digest_64(&[vec![Val::from_u64(7)]])
    );

    // Wrong output rejected.
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[51], &b7).is_err()
    );
    // Trailing byte rejected.
    let mut b7_trail = b7.clone();
    b7_trail.push(0);
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7_trail)
        .is_err()
    );
    // Mid-proof bit flip rejected.
    let mut b7_bad = b7;
    let mid = b7_bad.len() / 2;
    b7_bad[mid] ^= 1;
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7_bad)
        .is_err()
    );

    // 2. Hiding Protocol v7-zk (F9 02, 64 B keyed salts + >= 32 B seed)
    let v7zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7zk");
    let w7zk_bad = v7zk.generate(&record, "square_plus_one", &[7]).expect("w7zk_bad");
    assert!(
      v7zk
        .prove_with_seed("square_plus_one", &[7], &[50], w7zk_bad, &[0x5Au8; 32])
        .is_err(),
      "constant repeated-byte v7-zk seed must be rejected"
    );
    let w7zk = v7zk.generate(&record, "square_plus_one", &[7]).expect("w7zk");
    let seed: [u8; 32] =
      std::array::from_fn(|i| (i as u8).wrapping_mul(17).wrapping_add(0x5A));
    let p7zk = v7zk
      .prove_with_seed("square_plus_one", &[7], &[50], w7zk, &seed)
      .expect("p7zk");
    let b7zk = p7zk.to_bytes().expect("b7zk");
    let rep7zk =
      verify_v7_zk_with_backend(&v7zk, "square_plus_one", &[7], &[50], &b7zk)
        .expect("verify v7-zk");
    assert_eq!(rep7zk.mode, V7Mode::Zk);
    assert_eq!(rep7zk.mode.wire_header(), V7_ZK_WIRE_HEADER);
    assert_eq!(rep7zk.mode.salt_bytes(), 64);
    assert_eq!(rep7zk.shards, 1);

    // Wrong output and trailing bytes rejected.
    assert!(
      verify_v7_zk_with_backend(&v7zk, "square_plus_one", &[7], &[49], &b7zk)
        .is_err()
    );
    let mut b7zk_trail = b7zk;
    b7zk_trail.push(0);
    assert!(
      verify_v7_zk_with_backend(
        &v7zk,
        "square_plus_one",
        &[7],
        &[50],
        &b7zk_trail
      )
      .is_err()
    );
  }

  #[test]
  fn v7_dense_vk_codec_roundtrip_tamper_and_allowed_blob() {
    let (program, trace) = synthetic_v7_program();
    let plan = TracePlan::new(&program, trace).expect("plan");
    let v7 =
      V7Backend::for_verification(&plan, V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("v7 prod");
    let vk_bytes =
      v7_vk_to_bytes(v7.system(), V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("encode");
    let (decoded_sys, decoded_params) =
      v7_vk_from_bytes(&vk_bytes).expect("decode prod");
    assert_eq!(decoded_params, V7Parameters::INNER_ARITY16_DEFAULT);
    assert_eq!(decoded_sys.vk_digest_64, v7.vk_digest_64());
    assert_eq!(decoded_sys.circuits.len(), v7.system().circuits.len());
    // Re-encode bit-identically.
    let reencoded =
      v7_vk_to_bytes(&decoded_sys, decoded_params).expect("reencode");
    assert_eq!(reencoded, vk_bytes);

    // Reject layout version tamper, ext_deg tamper, digest tamper, trailing byte.
    let mut bad_ver = vk_bytes.clone();
    bad_ver[0] = 7;
    assert!(v7_vk_from_bytes(&bad_ver).is_err());

    let mut bad_ext = vk_bytes.clone();
    bad_ext[2] = 3;
    assert!(v7_vk_from_bytes(&bad_ext).is_err());

    let mut bad_dig = vk_bytes.clone();
    bad_dig[10] ^= 1;
    assert!(v7_vk_from_bytes(&bad_dig).is_err());

    let mut bad_trail = vk_bytes.clone();
    bad_trail.push(0);
    assert!(v7_vk_from_bytes(&bad_trail).is_err());

    // Allowed blob is exact 144 bytes using B2M16 (64B + 8B + 64B + 8B).
    let allowed = v7_allowed_blob(&vk_bytes, 0, &vk_bytes, 1);
    assert_eq!(allowed.len(), 144);
    assert_eq!(&allowed[..64], &v7_vk_b2m16_digest(&vk_bytes));
    let claim_dig = b2m16_digest_words(b"claim");
    let claim_root = Address::hash(b"claim");
    assert_eq!(claim_dig, digest64_words(claim_root.as_bytes()));
    let aggr_args = v7_aggr_args(&allowed, b"claim");
    assert_eq!(aggr_args.len(), 32);
    assert_eq!(&aggr_args[..16], &b2m16_digest_words(&allowed));
    assert_eq!(&aggr_args[16..], &claim_dig);
    let ixvm_claim = v7_outer_claim_ixvm(0, b"claim");
    assert_eq!(ixvm_claim.len(), 18);
    assert_eq!(&ixvm_claim[..2], &[1, 0]);
    assert_eq!(&ixvm_claim[2..], &claim_dig);
    let aggr_claim = v7_outer_claim_aggr(1, &allowed, b"claim");
    assert_eq!(aggr_claim.len(), 34);
    assert_eq!(&aggr_claim[..2], &[1, 1]);
    assert_eq!(&aggr_claim[2..], aggr_args.as_slice());

    // Protocol v7-zk dense VK layout 9 encodes cleanly.
    let v7zk =
      V7ZkBackend::for_verification(&plan, V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("v7zk prod");
    let zk_vk =
      v7_zk_vk_to_bytes(v7zk.system(), V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("encode v7-zk vk");
    assert_eq!(u16::from_le_bytes([zk_vk[0], zk_vk[1]]), KEY_LAYOUT_VERSION_V7_ZK);
    assert_eq!(u16::from_le_bytes([zk_vk[2], zk_vk[3]]), EXTENSION_DEGREE_V7);
    let (decoded, params) = v7_zk_vk_from_bytes(&zk_vk).expect("decode prod zk");
    assert_eq!(params, V7Parameters::INNER_ARITY16_DEFAULT);
    assert_eq!(decoded.vk_digest_64, v7zk.vk_digest_64());
    assert_eq!(v7_zk_vk_to_bytes(&decoded, params).unwrap(), zk_vk);
    assert!(v7_zk_vk_from_bytes(&vk_bytes).is_err());
    assert!(v7_vk_from_bytes(&zk_vk).is_err());
    // Full graph digest, stage-1 pins, fixed shape, minimum log degree.
    for index in [69, 84, 86, 90] {
      let mut bad = zk_vk.clone();
      bad[index] ^= 1;
      assert!(v7_zk_vk_from_bytes(&bad).is_err());
    }
    let mut bad_width = zk_vk.clone();
    bad_width[88..90].copy_from_slice(&7u16.to_le_bytes());
    assert!(v7_zk_vk_from_bytes(&bad_width).is_err());
    assert!(v7_zk_vk_from_bytes(&zk_vk[..zk_vk.len() - 1]).is_err());
    let mut trailing = zk_vk;
    trailing.push(0);
    assert!(v7_zk_vk_from_bytes(&trailing).is_err());
  }

  #[test]
  fn v7_dense_vk_checks_true_degrees_before_the_digest() {
    let (program, trace) = synthetic_v7_program();
    let plan = TracePlan::new(&program, trace).unwrap();
    let p = V7Parameters::INNER_ARITY16_DEFAULT;
    let plain = V7Backend::for_verification(&plan, p).unwrap();
    let zk = V7ZkBackend::for_verification(&plan, p).unwrap();
    let plain_bytes = v7_vk_to_bytes(plain.system(), p).unwrap();
    let zk_bytes = v7_zk_vk_to_bytes(zk.system(), p).unwrap();
    let (mut system, _) = v7_vk_from_bytes(&plain_bytes).unwrap();
    let (mut hidden, _) = v7_zk_vk_from_bytes(&zk_bytes).unwrap();
    // A graph digest computed from inconsistent metadata must not suffice.
    system.circuits[0].max_constraint_degree += 1;
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7VerifyingKey,
    );
    let bad = v7_vk_to_bytes(&system, p).unwrap();
    assert!(v7_vk_from_bytes(&bad).err().unwrap().contains("max_constraint_degree"));
    hidden.circuits[0].max_constraint_degree += 1;
    hidden.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &hidden.circuits,
      Blake2bDomain::V7ZkVerifyingKey,
    );
    let bad = v7_zk_vk_to_bytes(&hidden, p).unwrap();
    assert!(v7_zk_vk_from_bytes(&bad).err().unwrap().contains("max_constraint_degree"));

    // Exercise the wire checks directly with a tiny one-root graph.
    let c = &mut system.circuits[0];
    c.graph.lookup_prefix_len = 0;
    c.graph.lookups.clear();
    c.graph.nodes = vec![Node::IsTransition, Node::Mul(NodeId(0), NodeId(0))];
    c.graph.zeros = vec![NodeId(1)];
    c.max_constraint_degree = 1;
    let bad = v7_vk_to_bytes(&system, p).unwrap();
    assert!(v7_vk_from_bytes(&bad).err().unwrap().contains("quotient does not fit"));

    let c = &mut system.circuits[0];
    c.graph.nodes = vec![Node::IsFirstRow];
    for i in 0..4 {
      c.graph.nodes.push(Node::Mul(NodeId(i), NodeId(i)));
    }
    c.graph.zeros = vec![NodeId(4)];
    c.max_constraint_degree = 16;
    let bad = v7_vk_to_bytes(&system, p).unwrap();
    assert!(v7_vk_from_bytes(&bad).err().unwrap().contains("exceeds blowup"));
  }

  #[test]
  fn v7_dense_vk_rejects_unused_forbidden_lookup_prefix_nodes() {
    let (program, trace) = synthetic_v7_program();
    let plan = TracePlan::new(&program, trace).unwrap();
    let p = V7Parameters::INNER_ARITY16_DEFAULT;
    let plain = V7Backend::for_verification(&plan, p).unwrap();
    let bytes = v7_vk_to_bytes(plain.system(), p).unwrap();
    let (mut system, _) = v7_vk_from_bytes(&bytes).unwrap();
    for node in [
      Node::Public(0),
      Node::IsFirstRow,
      Node::IsLastRow,
      Node::IsTransition,
      Node::Var(ColRef {
        source: Source::Stage2,
        index: 0,
        offset: RowOffset::Current,
      }),
    ] {
      let c = &mut system.circuits[0];
      c.graph.nodes = vec![node];
      c.graph.lookup_prefix_len = 1;
      c.graph.lookups.clear();
      c.graph.zeros.clear();
      c.max_constraint_degree = 1;
      let bad = v7_vk_to_bytes(&system, p).unwrap();
      assert!(v7_vk_from_bytes(&bad).err().unwrap().contains("lookup prefix node"));
    }
    assert!(stark_key::check_compiler_contexts(&[], &[], 1).is_err());
  }

  #[test]
  fn v7_claim_digest_64_kats_framing_and_domain_separation() {
    let to_hex = |bs: &[u8; 64]| -> String {
      const HEX: &[u8; 16] = b"0123456789abcdef";
      let mut out = String::with_capacity(128);
      for &b in bs {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
      }
      out
    };

    // Exact cross-crate KAT vectors matching Cryptix `whir-prover` & Lean `v7ClaimDigest64`.
    let c_12_3 = vec![
      vec![Val::from_u64(1), Val::from_u64(2)],
      vec![Val::from_u64(3)],
    ];
    let c_1_23 = vec![
      vec![Val::from_u64(1)],
      vec![Val::from_u64(2), Val::from_u64(3)],
    ];
    let c_123 = vec![vec![Val::from_u64(1), Val::from_u64(2), Val::from_u64(3)]];

    let d_12_3 = v7_claim_digest_64(&c_12_3);
    let d_1_23 = v7_claim_digest_64(&c_1_23);
    let d_123 = v7_claim_digest_64(&c_123);

    assert_eq!(
      to_hex(&d_12_3),
      "9c27d5570463fa99eb3090525c72b09fb5d706d57d2adc6ee8965cebaa47cd4d\
       8abc4ca019b44b899c491e3efcba33bc5a19863a369376b9d4f7822aef4ab275"
    );
    assert_eq!(
      to_hex(&d_1_23),
      "acba5c4b33242babc1015f7f212dc17a7c3cd5285d8bb3cbda85d26e319c75cf\
       39e56d548d663e466b9135e3db50b2997fa211d33a9acde8072763f003c4c211"
    );

    // Adversarial boundary / splice distinctness.
    assert_ne!(d_12_3, d_1_23);
    assert_ne!(d_12_3, d_123);
    assert_ne!(d_1_23, d_123);

    // Empty claims list vs single empty claim row vs two empty claim rows.
    let d_empty = v7_claim_digest_64(&[]);
    let d_one_empty = v7_claim_digest_64(&[vec![]]);
    let d_two_empty = v7_claim_digest_64(&[vec![], vec![]]);
    assert_ne!(d_empty, d_one_empty);
    assert_ne!(d_empty, d_two_empty);
    assert_ne!(d_one_empty, d_two_empty);

    // Single-row helper `hash_publics_v7` equals `v7_claim_digest_64(&[row])`.
    assert_eq!(
      hash_publics_v7(&[Val::from_u64(1), Val::from_u64(2), Val::from_u64(3)]),
      d_123
    );
    assert_eq!(hash_publics_v7(&[]), d_one_empty);
    assert_ne!(hash_publics_v7(&[]), d_empty);

    // Strict domain separation from `Blake2bDomain::V7VerifyingKey` (both framed & raw).
    let mut framed_12_3 = Vec::new();
    for w in [2u64, 2, 1, 2, 1, 3] {
      framed_12_3.extend_from_slice(&w.to_le_bytes());
    }
    assert_eq!(d_12_3, Blake2bDomain::V7Claim.hash_bytes(&framed_12_3));
    assert_ne!(d_12_3, Blake2bDomain::V7VerifyingKey.hash_bytes(&framed_12_3));
    let mut raw_123 = Vec::new();
    for w in [1u64, 2, 3] {
      raw_123.extend_from_slice(&w.to_le_bytes());
    }
    assert_ne!(d_12_3, Blake2bDomain::V7VerifyingKey.hash_bytes(&raw_123));
    assert_ne!(d_123, Blake2bDomain::V7VerifyingKey.hash_bytes(&raw_123));
  }
}
