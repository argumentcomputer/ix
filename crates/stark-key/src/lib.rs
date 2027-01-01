//! (De)serialization of the verifier's key: `System<AiurConfig>`.
//!
//! The verifier needs each circuit's *compiled* constraint data (the flat,
//! interned node vector, the constraint roots, the compiled lookups, and the
//! widths/degrees), the shared preprocessed commitment, the preprocessed
//! index map, and the commitment + FRI parameters (which seed the config's
//! challenger). The prover-only preprocessed *traces* (the large gadget
//! tables) are reconstructed/committed separately and are NOT serialized.
//!
//! This is a **hand-written, serde-free** codec against the public fields of
//! `System`, `system::Circuit`, `graph::ConstraintGraph`, `Node`, `NodeId`,
//! `ColRef`, `Lookup`, `CommitmentParameters`, `FriParameters`.
//!
//! The recursive verifier hashes every vk byte (digest binding) and parses
//! them in-circuit, so the format optimizes for density: u16 node ids
//! (per-circuit graphs are far below 65k nodes), the Var (source, offset)
//! packed into the tag byte, a small/big constant split, and u16 zeros and
//! lookup references. The logUp constraints are never serialized — they are
//! evaluated directly by both verifiers from the compiled lookups.
//! The in-circuit mirror lives in the formal MultiStark programs
//! (`MultiStark/MultiStark/Modules/SystemDeserialize.lean`); they must stay byte-identical.
//!
//! # Wire format (v6, Fp^3, dense)
//!
//! ```text
//! GLOBAL HEADER
//!   u16 LE       key_layout_version = 7 (fail-closed; rejects the v6 layout
//!                without the pinning flag, and v5)
//!   u16 LE       extension_degree = 3  (Fp[X]/(X^3 - X - 1); rejects Fp^2!)
//!   u16 LE       fri_batching = 1      (1 = Tensor; rejects Horner!)
//!   32 bytes     vk_digest             (BLAKE3 derive_key("multi-stark/v6/vk"),
//!                                       recomputed & checked on decode)
//!   8 x u16 LE   commitment + FRI parameters (log_blowup, cap_height,
//!                log_final_poly_len, max_log_arity, num_queries,
//!                commit_proof_of_work_bits, query_proof_of_work_bits),
//!                then the required stage-1 pinning flag (1).
//!   u16          circuit count
//! PER-CIRCUIT RECORDS (circuit count times; no outer length prefix)
//!   u16 main_width, u16 preprocessed_width, u32 preprocessed_height,
//!   u16 max_constraint_degree (combined user + logUp),
//!   u8 lookup_group_size (k: lookups per chained accumulator step)
//!   u16 node_count, u16 lookup_prefix_len, then node_count nodes, each a u8 tag then payload:
//!     0  ConstSmall: u16 LE canonical value
//!     1  ConstBig:   u64 LE canonical value
//!     2  Public:     u8 index
//!     3 IsFirstRow · 4 IsLastRow · 5 IsTransition (no payload)
//!     6 Add · 7 Sub · 8 Mul: u16 LE, u16 LE child node ids
//!     9  Neg: u16 LE child node id
//!     10..=15  Var (tag = 10 + 2*source + offset; source 0 Preprocessed
//!              1 Main 2 Stage2, offset 0 current 1 next): u16 LE column
//!   u16 zero_count, then zero_count x u16 LE constraint-root node ids
//!   u16 lookup_count, then per lookup:
//!     u16 LE multiplicity node id
//!     u16 LE arg count, then arg_count x u16 LE arg node ids
//! TRAILER
//!   u8           preprocessed commit flag (0 = None / 1 = Some)
//!   [u16 + 32-byte digests]   MerkleCap, if flag = 1
//!   u16 x circuit count       preprocessed indices (0xFFFF = None)
//! ```
//!
//! Per-node `degrees` are NOT serialized: they are derived (Const/Public/
//! IsTransition = 0, Var/IsFirstRow/IsLastRow = 1, Add/Sub = max of children,
//! Mul = checked sum, Neg = child) and recomputed on decode in node order
//! (children precede parents in the compiled vector). Goldilocks constants are
//! written canonically and validated on read (values `>= P` or `<= u16::MAX`
//! encoded with `ConstBig` tag 1 are rejected).
//!
//! Every parameter that affects soundness is in the header, and multi-stark
//! seeds the transcript with it (the pinning flag as one more `u64`, `1`,
//! after the seven parameters when it is set).
//! [`from_bytes`] rejects a key whose parameters are below the Protocol v6
//! 128-bit security floor ([`security::check`]).
//!
//! Every decoded key requires stage-1 pinning and carries its row budgets
//! ([`admission::row_budget`]) so the batch verifier rejects an oversized batch.

pub mod admission;
pub mod batch;
pub mod range;
pub mod security;

use multi_stark::{
  config::{ProofConfig, ProtocolVersion},
  expr::{ColRef, RowOffset, Source},
  graph::{ConstraintGraph, Node, NodeId},
  lookup::Lookup,
  p3_adapter::fri_batching::FriBatching,
  p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField},
  system::{Circuit, System, compute_vk_digest},
  types::{
    Commitment, CommitmentParameters, ExtVal3, FriParameters,
    GoldilocksBlake3V6Config as AiurConfig, GoldilocksBlake3V6ZkConfig, Val,
  },
};

/// Version of the key layout, the first `u16` of a key: the Protocol v6 header
/// with the stage-1 pinning flag as an eighth parameter. A key of the earlier
/// layout (`6`, seven parameters) has its circuit count where this layout has
/// the flag; the version check rejects it instead of reading it shifted. The
/// version is bound neither into `vk_digest` nor into the challenger seed.
pub const KEY_LAYOUT_VERSION: u16 = 7;
/// Wire extension degree required by production Ix (Fp^3 = Fp[X]/(X^3 - X - 1)).
pub const EXTENSION_DEGREE: u16 = 3;
/// Wire FRI batching tag required by production Ix (`FriBatching::Tensor`).
pub const FRI_BATCHING_TENSOR: u16 = 1;
/// Wire stage-1 pinning flag required by production Ix (Release 0.5).
pub const STAGE_1_PINNING_REQUIRED: u16 = 1;

/// Sentinel for `None` in the preprocessed-index trailer.
const NO_PREP_INDEX: u16 = u16::MAX;

// ════════════════════════════════════════════════════════════════════════════
// Wire-format bounds & diagnostics
// ════════════════════════════════════════════════════════════════════════════

/// Per-circuit Protocol v6 verifying-key wire-format counts and bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitWireStats {
  pub index: usize,
  pub name: Option<String>,
  pub main_width: usize,
  pub preprocessed_width: usize,
  pub preprocessed_height: usize,
  pub max_constraint_degree: usize,
  pub lookup_group_size: usize,
  pub nodes: usize,
  pub lookup_prefix_len: usize,
  pub zeros: usize,
  pub lookups: usize,
  pub max_lookup_args: usize,
  pub max_col_index: usize,
  pub max_public_index: usize,
  pub max_node_id: u32,
}

impl CircuitWireStats {
  /// Human-readable circuit identifier (`circuit[i] (name)` or `circuit[i]`).
  pub fn label(&self) -> String {
    match &self.name {
      Some(name) => format!("circuit[{}] ({name})", self.index),
      None => format!("circuit[{}]", self.index),
    }
  }

  /// Largest `u16`-bounded count/index in this circuit (useful for sorting
  /// circuits closest to or above the `65535` Protocol v6 wire limit).
  pub fn max_u16_field(&self) -> usize {
    let max_node_id = usize::try_from(self.max_node_id).unwrap_or(usize::MAX);
    self
      .nodes
      .max(self.zeros)
      .max(self.lookup_prefix_len)
      .max(self.lookups)
      .max(self.main_width)
      .max(self.preprocessed_width)
      .max(self.max_constraint_degree)
      .max(self.max_lookup_args)
      .max(self.max_col_index)
      .max(max_node_id)
  }

  /// Exact Protocol v6 wire-format limit violations for this circuit (empty if
  /// the circuit fits within all `u8`/`u16`/`u32` wire fields).
  pub fn violations(&self) -> Vec<String> {
    let u16_max = usize::from(u16::MAX);
    let u8_max = usize::from(u8::MAX);
    let mut out = Vec::new();
    if self.main_width > u16_max {
      out.push(format!("main_width={} > {u16_max}", self.main_width));
    }
    if self.preprocessed_width > u16_max {
      out.push(format!(
        "preprocessed_width={} > {u16_max}",
        self.preprocessed_width
      ));
    }
    if u32::try_from(self.preprocessed_height).is_err() {
      out.push(format!(
        "preprocessed_height={} > {}",
        self.preprocessed_height,
        u32::MAX
      ));
    }
    if self.max_constraint_degree > u16_max {
      out.push(format!(
        "max_constraint_degree={} > {u16_max}",
        self.max_constraint_degree
      ));
    }
    if self.lookup_group_size > u8_max {
      out.push(format!(
        "lookup_group_size={} > {u8_max}",
        self.lookup_group_size
      ));
    }
    if self.nodes > u16_max {
      out.push(format!("nodes={} > {u16_max}", self.nodes));
    }
    if self.lookup_prefix_len > u16_max {
      out.push(format!(
        "lookup_prefix_len={} > {u16_max}",
        self.lookup_prefix_len
      ));
    }
    if self.zeros > u16_max {
      out.push(format!("zeros={} > {u16_max}", self.zeros));
    }
    if self.lookups > u16_max {
      out.push(format!("lookups={} > {u16_max}", self.lookups));
    }
    if self.max_lookup_args > u16_max {
      out.push(format!("max_lookup_args={} > {u16_max}", self.max_lookup_args));
    }
    if self.max_col_index > u16_max {
      out.push(format!("col_index={} > {u16_max}", self.max_col_index));
    }
    if self.max_public_index > u8_max {
      out.push(format!("public_index={} > {u8_max}", self.max_public_index));
    }
    if self.max_node_id > u32::from(u16::MAX) {
      out.push(format!("NodeId={} > {u16_max}", self.max_node_id));
    }
    out
  }
}

fn circuit_label(index: usize, names: Option<&[String]>) -> String {
  match names.and_then(|ns| ns.get(index)) {
    Some(name) => format!("circuit[{index}] ({name})"),
    None => format!("circuit[{index}]"),
  }
}

/// Inspect Protocol v6 wire-format sizes for every circuit in `system`.
pub fn circuit_wire_stats(
  system: &System<AiurConfig>,
  circuit_names: Option<&[String]>,
) -> Vec<CircuitWireStats> {
  system
    .circuits
    .iter()
    .enumerate()
    .map(|(index, circuit)| {
      let compiled = &circuit.graph;
      let mut max_col_index = 0usize;
      let mut max_public_index = 0usize;
      let mut max_node_id = 0u32;
      for node in &compiled.nodes {
        match node {
          Node::Var(col) => {
            max_col_index = max_col_index
              .max(usize::try_from(col.index).unwrap_or(usize::MAX));
          },
          Node::Public(i) => {
            max_public_index =
              max_public_index.max(usize::try_from(*i).unwrap_or(usize::MAX));
          },
          Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
            max_node_id = max_node_id.max(a.0).max(b.0);
          },
          Node::Neg(a) => max_node_id = max_node_id.max(a.0),
          Node::Const(_)
          | Node::IsFirstRow
          | Node::IsLastRow
          | Node::IsTransition => {},
        }
      }
      for &z in &compiled.zeros {
        max_node_id = max_node_id.max(z.0);
      }
      let mut max_lookup_args = 0usize;
      for lookup in &compiled.lookups {
        max_node_id = max_node_id.max(lookup.multiplicity.0);
        max_lookup_args = max_lookup_args.max(lookup.args.len());
        for &arg in &lookup.args {
          max_node_id = max_node_id.max(arg.0);
        }
      }
      CircuitWireStats {
        index,
        name: circuit_names.and_then(|ns| ns.get(index)).cloned(),
        main_width: circuit.main_width,
        preprocessed_width: circuit.preprocessed_width,
        preprocessed_height: circuit.preprocessed_height,
        max_constraint_degree: circuit.max_constraint_degree,
        lookup_group_size: circuit.lookup_group_size,
        nodes: compiled.nodes.len(),
        lookup_prefix_len: compiled.lookup_prefix_len,
        zeros: compiled.zeros.len(),
        lookups: compiled.lookups.len(),
        max_lookup_args,
        max_col_index,
        max_public_index,
        max_node_id,
      }
    })
    .collect()
}

/// Check that every circuit in `system` fits in the Protocol v6 verifying-key
/// wire format (`u16`/`u8` fields), returning a detailed error listing every
/// overflowing circuit and field vs `65535` if any limit is exceeded.
pub fn check_wire_limits(
  system: &System<AiurConfig>,
  circuit_names: Option<&[String]>,
) -> Result<(), String> {
  use std::fmt::Write as _;
  let u16_max = usize::from(u16::MAX);
  if system.circuits.len() > u16_max {
    return Err(format!(
      "stark-key v6 wire format overflow: circuit_count={} exceeds u16::MAX ({u16_max})",
      system.circuits.len()
    ));
  }
  let mut bad: Vec<(CircuitWireStats, Vec<String>)> =
    circuit_wire_stats(system, circuit_names)
      .into_iter()
      .filter_map(|s| {
        let v = s.violations();
        if v.is_empty() { None } else { Some((s, v)) }
      })
      .collect();
  if bad.is_empty() {
    return Ok(());
  }
  bad.sort_by(|a, b| {
    b.0
      .max_u16_field()
      .cmp(&a.0.max_u16_field())
      .then_with(|| a.0.index.cmp(&b.0.index))
  });
  let total = bad.len();
  let mut msg = format!(
    "stark-key v6 wire format overflow: {total} circuit(s) exceed u16/u8 limits (max {u16_max}):"
  );
  let shown = total.min(32);
  for (stats, violations) in &bad[..shown] {
    let _ = write!(
      msg,
      "\n  - {}: {} (nodes={}, zeros={}, lookup_prefix_len={}, lookups={}, main_width={})",
      stats.label(),
      violations.join(", "),
      stats.nodes,
      stats.zeros,
      stats.lookup_prefix_len,
      stats.lookups,
      stats.main_width,
    );
  }
  if total > shown {
    let _ =
      write!(msg, "\n  ... and {} more overflowing circuit(s)", total - shown);
  }
  Err(msg)
}

// ════════════════════════════════════════════════════════════════════════════
// Encoder — System<AiurConfig> -> bytes
// ════════════════════════════════════════════════════════════════════════════

fn push_u8(
  buf: &mut Vec<u8>,
  v: usize,
  context: &str,
  field: &str,
) -> Result<(), String> {
  let v = u8::try_from(v).map_err(|_err| {
    format!("{context}: {field}={v} exceeds u8::MAX ({})", u8::MAX)
  })?;
  buf.push(v);
  Ok(())
}

fn push_u16(
  buf: &mut Vec<u8>,
  v: usize,
  context: &str,
  field: &str,
) -> Result<(), String> {
  let v = u16::try_from(v).map_err(|_err| {
    format!("{context}: {field}={v} exceeds u16::MAX ({})", u16::MAX)
  })?;
  buf.extend_from_slice(&v.to_le_bytes());
  Ok(())
}

fn push_u32(
  buf: &mut Vec<u8>,
  v: usize,
  context: &str,
  field: &str,
) -> Result<(), String> {
  let v = u32::try_from(v).map_err(|_err| {
    format!("{context}: {field}={v} exceeds u32::MAX ({})", u32::MAX)
  })?;
  buf.extend_from_slice(&v.to_le_bytes());
  Ok(())
}

/// Node ids on the wire are u16: per-circuit graphs are far below 65k
/// nodes (the whole kernel system is ~140k across 800+ circuits).
fn push_node_id(
  buf: &mut Vec<u8>,
  id: NodeId,
  context: &str,
  field: &str,
) -> Result<(), String> {
  let id_u16 = u16::try_from(id.0).map_err(|_err| {
    format!(
      "{context}: {field} NodeId={} exceeds u16::MAX ({})",
      id.0,
      u16::MAX
    )
  })?;
  buf.extend_from_slice(&id_u16.to_le_bytes());
  Ok(())
}

fn push_node(
  buf: &mut Vec<u8>,
  node: &Node<Val>,
  context: &str,
) -> Result<(), String> {
  match node {
    Node::Const(c) => {
      // Small/big constant split: most constants (selector weights, small
      // literals) fit u16.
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
      // Var tag packs (source, offset): 10 + 2·source + offset.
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
      let index = u16::try_from(col.index).map_err(|_err| {
        format!(
          "{context}: col.index={} exceeds u16::MAX ({})",
          col.index,
          u16::MAX
        )
      })?;
      buf.extend_from_slice(&index.to_le_bytes());
      Ok(())
    },
    Node::Public(i) => {
      buf.push(2);
      let idx = u8::try_from(*i).map_err(|_err| {
        format!("{context}: public_index={i} exceeds u8::MAX ({})", u8::MAX)
      })?;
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
      push_node_id(buf, *a, context, "Add.lhs")?;
      push_node_id(buf, *b, context, "Add.rhs")
    },
    Node::Sub(a, b) => {
      buf.push(7);
      push_node_id(buf, *a, context, "Sub.lhs")?;
      push_node_id(buf, *b, context, "Sub.rhs")
    },
    Node::Mul(a, b) => {
      buf.push(8);
      push_node_id(buf, *a, context, "Mul.lhs")?;
      push_node_id(buf, *b, context, "Mul.rhs")
    },
    Node::Neg(a) => {
      buf.push(9);
      push_node_id(buf, *a, context, "Neg")
    },
  }
}

/// One circuit record. Nothing derivable is serialized: `constraint_count`
/// (= zeros + ⌈L/k⌉·D), `stage_2_width` (= max(⌈L/k⌉, 1)·D), `num_publics`
/// (= 4·D),
/// and `lookup_prefix_len` (= 1 + max node id reachable from the lookups)
/// are all recomputed on decode, and the Lean reader derives the observed
/// shape limbs the same way.
fn encode_circuit(
  buf: &mut Vec<u8>,
  circuit: &Circuit<Val>,
  context: &str,
) -> Result<(), String> {
  let compiled = &circuit.graph;
  push_u16(buf, circuit.main_width, context, "main_width")?;
  push_u16(buf, circuit.preprocessed_width, context, "preprocessed_width")?;
  // u32: the Bytes2 table height is exactly 65536.
  push_u32(buf, circuit.preprocessed_height, context, "preprocessed_height")?;
  // Combined max degree (user graph + analytic logUp), as observed. Not
  // derivable cheaply in-circuit (it would need a full degree pass).
  push_u16(
    buf,
    circuit.max_constraint_degree,
    context,
    "max_constraint_degree",
  )?;
  // The lookup group size is a free per-circuit choice (it changes the
  // constraint structure, not just counts), so it must be serialized.
  push_u8(buf, circuit.lookup_group_size, context, "lookup_group_size")?;
  push_u16(buf, compiled.nodes.len(), context, "nodes.len")?;
  push_u16(buf, compiled.lookup_prefix_len, context, "lookup_prefix_len")?;
  for node in &compiled.nodes {
    push_node(buf, node, context)?;
  }
  push_u16(buf, compiled.zeros.len(), context, "zeros.len")?;
  for &z in &compiled.zeros {
    push_node_id(buf, z, context, "zeros")?;
  }
  push_u16(buf, compiled.lookups.len(), context, "lookups.len")?;
  for lookup in &compiled.lookups {
    push_node_id(buf, lookup.multiplicity, context, "lookup.multiplicity")?;
    push_u16(buf, lookup.args.len(), context, "lookup.args.len")?;
    for &arg in &lookup.args {
      push_node_id(buf, arg, context, "lookup.arg")?;
    }
  }
  Ok(())
}

/// Fallible verifying-key serializer returning exact per-circuit overflow
/// diagnostics (including optional circuit names) if any Protocol v6 wire
/// field exceeds its `u8`/`u16`/`u32` bound. Output bytes are bit-identical
/// to [`to_bytes`].
pub fn try_to_bytes_named(
  system: &System<AiurConfig>,
  commitment_parameters: CommitmentParameters,
  fri_parameters: FriParameters,
  circuit_names: Option<&[String]>,
) -> Result<Vec<u8>, String> {
  if system.config.protocol_version() != ProtocolVersion::V6 {
    return Err("stark-key only encodes Protocol v6 systems".into());
  }
  if system.config.fri_batching() != FriBatching::Tensor {
    return Err("stark-key requires FriBatching::Tensor".into());
  }
  check_wire_limits(system, circuit_names)?;
  let mut buf = Vec::new();
  push_u16(
    &mut buf,
    usize::from(KEY_LAYOUT_VERSION),
    "vk header",
    "key_layout_version",
  )?;
  push_u16(
    &mut buf,
    usize::from(EXTENSION_DEGREE),
    "vk header",
    "extension_degree",
  )?;
  push_u16(
    &mut buf,
    usize::from(FRI_BATCHING_TENSOR),
    "vk header",
    "fri_batching",
  )?;
  buf.extend_from_slice(&system.vk_digest);
  push_u16(
    &mut buf,
    commitment_parameters.log_blowup,
    "vk header",
    "log_blowup",
  )?;
  push_u16(
    &mut buf,
    commitment_parameters.cap_height,
    "vk header",
    "cap_height",
  )?;
  push_u16(
    &mut buf,
    fri_parameters.log_final_poly_len,
    "vk header",
    "log_final_poly_len",
  )?;
  push_u16(
    &mut buf,
    fri_parameters.max_log_arity,
    "vk header",
    "max_log_arity",
  )?;
  push_u16(&mut buf, fri_parameters.num_queries, "vk header", "num_queries")?;
  push_u16(
    &mut buf,
    fri_parameters.commit_proof_of_work_bits,
    "vk header",
    "commit_proof_of_work_bits",
  )?;
  push_u16(
    &mut buf,
    fri_parameters.query_proof_of_work_bits,
    "vk header",
    "query_proof_of_work_bits",
  )?;
  push_u16(
    &mut buf,
    usize::from(system.config.stage_1_pinning()),
    "vk header",
    "stage_1_pinning",
  )?;
  push_u16(&mut buf, system.circuits.len(), "vk header", "circuit_count")?;
  for (ci, circuit) in system.circuits.iter().enumerate() {
    let label = circuit_label(ci, circuit_names);
    encode_circuit(&mut buf, circuit, &label)?;
  }
  match &system.preprocessed_commit {
    None => buf.push(0),
    Some(c) => {
      buf.push(1);
      push_u16(
        &mut buf,
        c.roots().len(),
        "vk trailer",
        "preprocessed_cap_roots",
      )?;
      for digest in c.roots() {
        buf.extend_from_slice(digest);
      }
    },
  }
  for (ci, idx) in system.preprocessed_indices.iter().enumerate() {
    match idx {
      None => buf.extend_from_slice(&NO_PREP_INDEX.to_le_bytes()),
      Some(i) => {
        let label = circuit_label(ci, circuit_names);
        let v = u16::try_from(*i).map_err(|_err| {
          format!(
            "{label}: preprocessed_index={i} exceeds u16::MAX ({})",
            u16::MAX
          )
        })?;
        if v == NO_PREP_INDEX {
          return Err(format!(
            "{label}: preprocessed_index={v} collides with NO_PREP_INDEX sentinel ({NO_PREP_INDEX})"
          ));
        }
        buf.extend_from_slice(&v.to_le_bytes());
      },
    }
  }
  Ok(buf)
}

/// The protocol version a hiding key starts with: hiding keys keep the `v6`
/// header word, which a decoder of [`KEY_LAYOUT_VERSION`] keys rejects.
pub const ZK_KEY_PROTOCOL_VERSION: u16 = 6;

/// Serialize the verifying key of a hiding (`v6-zk`) system in the layout of
/// CertiFRI's hiding-key decoder (`CertiFriP3/WireZk.lean`, `zkKey`): the
/// header `6, 3, 1`, the circuits' digest (in the `v6-zk` verifying-key
/// domain, as the system carries it), the seven commitment and FRI
/// parameters, the randomizer width and the least log trace height, then the
/// circuits and the trailer of [`try_to_bytes`].
pub fn try_to_bytes_zk(
  system: &System<GoldilocksBlake3V6ZkConfig>,
  commitment_parameters: CommitmentParameters,
  fri_parameters: FriParameters,
) -> Result<Vec<u8>, String> {
  if system.config.fri_batching() != FriBatching::Tensor {
    return Err("stark-key requires FriBatching::Tensor".into());
  }
  let mut buf = Vec::new();
  let header = "zk vk header";
  push_u16(
    &mut buf,
    usize::from(ZK_KEY_PROTOCOL_VERSION),
    header,
    "protocol_version",
  )?;
  push_u16(
    &mut buf,
    usize::from(EXTENSION_DEGREE),
    header,
    "extension_degree",
  )?;
  push_u16(&mut buf, usize::from(FRI_BATCHING_TENSOR), header, "fri_batching")?;
  buf.extend_from_slice(&system.vk_digest);
  for (value, field) in [
    (commitment_parameters.log_blowup, "log_blowup"),
    (commitment_parameters.cap_height, "cap_height"),
    (fri_parameters.log_final_poly_len, "log_final_poly_len"),
    (fri_parameters.max_log_arity, "max_log_arity"),
    (fri_parameters.num_queries, "num_queries"),
    (fri_parameters.commit_proof_of_work_bits, "commit_proof_of_work_bits"),
    (fri_parameters.query_proof_of_work_bits, "query_proof_of_work_bits"),
    (system.config.randomizer_width(), "randomizer_width"),
    (system.config.min_log_degree(), "min_log_degree"),
  ] {
    push_u16(&mut buf, value, header, field)?;
  }
  push_u16(&mut buf, system.circuits.len(), header, "circuit_count")?;
  for (ci, circuit) in system.circuits.iter().enumerate() {
    encode_circuit(&mut buf, circuit, &circuit_label(ci, None))?;
  }
  match &system.preprocessed_commit {
    None => buf.push(0),
    Some(c) => {
      buf.push(1);
      push_u16(
        &mut buf,
        c.roots().len(),
        "zk vk trailer",
        "preprocessed_cap_roots",
      )?;
      for digest in c.roots() {
        buf.extend_from_slice(digest);
      }
    },
  }
  for (ci, idx) in system.preprocessed_indices.iter().enumerate() {
    let v = match idx {
      None => NO_PREP_INDEX,
      Some(i) => {
        u16::try_from(*i).ok().filter(|v| *v != NO_PREP_INDEX).ok_or_else(
          || format!("circuit {ci}: preprocessed_index={i} does not fit"),
        )?
      },
    };
    buf.extend_from_slice(&v.to_le_bytes());
  }
  Ok(buf)
}

/// Fallible counterpart to [`to_bytes`] returning exact circuit-index and
/// field overflow errors instead of panicking.
pub fn try_to_bytes(
  system: &System<AiurConfig>,
  commitment_parameters: CommitmentParameters,
  fri_parameters: FriParameters,
) -> Result<Vec<u8>, String> {
  try_to_bytes_named(system, commitment_parameters, fri_parameters, None)
}

/// Serialize the verifying key `System<AiurConfig>` (preprocessed traces are
/// skipped — see the module docs). The config's construction parameters are
/// passed alongside because [`AiurConfig`] doesn't expose them back; they are
/// written first so the decoder can rebuild the config.
pub fn to_bytes(
  system: &System<AiurConfig>,
  commitment_parameters: CommitmentParameters,
  fri_parameters: FriParameters,
) -> Vec<u8> {
  try_to_bytes(system, commitment_parameters, fri_parameters)
    .unwrap_or_else(|err| panic!("{err}"))
}

// ════════════════════════════════════════════════════════════════════════════
// Decoder — bytes -> System<AiurConfig>
// ════════════════════════════════════════════════════════════════════════════

/// Cursor over one byte region.
struct Seg<'a> {
  buf: &'a [u8],
  pos: usize,
}

impl<'a> Seg<'a> {
  fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    let end = self.pos.checked_add(n).ok_or("length overflow")?;
    if end > self.buf.len() {
      return Err(format!("eof: need {n} at offset {}", self.pos));
    }
    let s = &self.buf[self.pos..end];
    self.pos = end;
    Ok(s)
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
  fn node_id(&mut self) -> Result<NodeId, String> {
    Ok(NodeId(u32::from(self.u16()?)))
  }
  fn u64(&mut self) -> Result<u64, String> {
    Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
  }
  fn done(&self, what: &str) -> Result<(), String> {
    if self.pos != self.buf.len() {
      return Err(format!(
        "{what}: consumed {} of {} bytes",
        self.pos,
        self.buf.len()
      ));
    }
    Ok(())
  }
}

fn decode_node(seg: &mut Seg<'_>) -> Result<Node<Val>, String> {
  Ok(match seg.u8()? {
    0 => Node::Const(Val::from_u16(seg.u16()?)),
    1 => {
      let raw = seg.u64()?;
      if u16::try_from(raw).is_ok() {
        return Err(format!("non-canonical ConstBig encoding for {raw}"));
      }
      if raw >= Val::ORDER_U64 {
        return Err(format!("non-canonical Goldilocks constant {raw}"));
      }
      Node::Const(Val::from_u64(raw))
    },
    2 => Node::Public(u32::from(seg.u8()?)),
    3 => Node::IsFirstRow,
    4 => Node::IsLastRow,
    5 => Node::IsTransition,
    6 => Node::Add(seg.node_id()?, seg.node_id()?),
    7 => Node::Sub(seg.node_id()?, seg.node_id()?),
    8 => Node::Mul(seg.node_id()?, seg.node_id()?),
    9 => Node::Neg(seg.node_id()?),
    t @ 10..=15 => {
      let v = t - 10;
      let source = match v / 2 {
        0 => Source::Preprocessed,
        1 => Source::Main,
        _ => Source::Stage2,
      };
      let offset =
        if v % 2 == 0 { RowOffset::Current } else { RowOffset::Next };
      let index = u32::from(seg.u16()?);
      Node::Var(ColRef { source, offset, index })
    },
    t => return Err(format!("bad node tag {t}")),
  })
}

/// Recompute per-node degree multiples in node order (children precede parents
/// in the compiled vector).
fn recompute_degrees(nodes: &[Node<Val>]) -> Result<Vec<u32>, String> {
  let mut degrees: Vec<u32> = Vec::with_capacity(nodes.len());
  let get = |degrees: &[u32], id: NodeId| -> Result<u32, String> {
    degrees
      .get(id.0 as usize)
      .copied()
      .ok_or_else(|| format!("node child id {} out of topological order", id.0))
  };
  for node in nodes {
    let d = match *node {
      Node::Const(_) | Node::Public(_) | Node::IsTransition => 0,
      Node::Var(_) | Node::IsFirstRow | Node::IsLastRow => 1,
      Node::Add(a, b) | Node::Sub(a, b) => {
        get(&degrees, a)?.max(get(&degrees, b)?)
      },
      Node::Mul(a, b) => get(&degrees, a)?
        .checked_add(get(&degrees, b)?)
        .ok_or_else(|| "constraint node degree overflow".to_string())?,
      Node::Neg(a) => get(&degrees, a)?,
    };
    degrees.push(d);
  }
  Ok(degrees)
}

/// The quotient of a circuit fits in its chunks for every trace height
/// `n = 2^k`, `k <= Val::TWO_ADICITY` (multi-stark `ConstraintGraph::quotient_fits`,
/// CertiFRI `Graph.quotientFits`). The recorded `max_constraint_degree` counts
/// the transition selector as degree zero; on the trace domain it is the
/// polynomial `X - g^-1` of degree one, so this check uses the true degrees:
/// columns and the first-row and last-row selectors of degree `n - 1`, the
/// transition selector of degree one. Every zero, and for every lookup group
/// the product of its messages with a difference of the lookup trace and, for
/// each lookup, its multiplicity times the other messages, has degree below
/// `(quotient_degree + 1) * n`.
fn check_quotient_fits(
  nodes: &[Node<Val>],
  zeros: &[NodeId],
  lookups: &[Lookup<NodeId>],
  max_constraint_degree: usize,
  lookup_group_size: usize,
) -> Result<(), String> {
  let quotient_degree =
    (max_constraint_degree.max(2) - 1).next_power_of_two() as u128;
  let size = lookup_group_size.max(1);
  let groups = lookups.len().div_ceil(size).max(1);
  for k in 0..=Val::TWO_ADICITY {
    let n = 1u128 << k;
    let mut degs: Vec<u128> = Vec::with_capacity(nodes.len());
    for node in nodes {
      let d = match *node {
        Node::Const(_) | Node::Public(_) => 0,
        Node::Var(_) | Node::IsFirstRow | Node::IsLastRow => n - 1,
        Node::IsTransition => 1,
        Node::Add(a, b) | Node::Sub(a, b) => {
          degs[a.0 as usize].max(degs[b.0 as usize])
        },
        Node::Mul(a, b) => {
          degs[a.0 as usize].saturating_add(degs[b.0 as usize])
        },
        Node::Neg(a) => degs[a.0 as usize],
      };
      degs.push(d);
    }
    let cap = (quotient_degree + 1) * n;
    let too_large = |what: &str| {
      Err(format!(
        "{what} does not fit {quotient_degree} quotient chunks at trace height 2^{k}"
      ))
    };
    if zeros.iter().any(|z| degs[z.0 as usize] >= cap) {
      return too_large("a constraint");
    }
    for g in 0..groups {
      let start = (g * size).min(lookups.len());
      let end = ((g + 1) * size).min(lookups.len());
      let group = &lookups[start..end];
      let arg_degs: Vec<u128> = group
        .iter()
        .map(|l| l.args.iter().map(|a| degs[a.0 as usize]).max().unwrap_or(0))
        .collect();
      let s = arg_degs.iter().fold(0u128, |acc, d| acc.saturating_add(*d));
      if s.saturating_add(n - 1) >= cap {
        return too_large("a lookup group");
      }
      for (l, m) in group.iter().zip(&arg_degs) {
        if degs[l.multiplicity.0 as usize].saturating_add(s - m) >= cap {
          return too_large("a lookup multiplicity");
        }
      }
    }
  }
  Ok(())
}
fn decode_circuit(seg: &mut Seg<'_>) -> Result<Circuit<Val>, String> {
  let main_width = seg.u16()? as usize;
  let preprocessed_width = seg.u16()? as usize;
  let preprocessed_height = seg.u32_usize()?;
  if preprocessed_height == 0 {
    if preprocessed_width != 0 {
      return Err(format!(
        "nonzero preprocessed_width {preprocessed_width} with zero preprocessed_height"
      ));
    }
  } else if !preprocessed_height.is_power_of_two() {
    return Err(format!(
      "preprocessed_height {preprocessed_height} is not a power of two"
    ));
  }
  let max_constraint_degree = seg.u16()? as usize;
  let lookup_group_size = seg.u8()? as usize;
  if !(1..=multi_stark::lookup::MAX_LOOKUP_GROUP).contains(&lookup_group_size) {
    return Err(format!("bad lookup group size {lookup_group_size}"));
  }
  let node_count = seg.u16()? as usize;
  let lookup_prefix_len = seg.u16()? as usize;
  if lookup_prefix_len > node_count {
    return Err(format!(
      "lookup_prefix_len {lookup_prefix_len} exceeds node_count {node_count}"
    ));
  }
  let mut nodes = Vec::with_capacity(node_count);
  for _ in 0..node_count {
    nodes.push(decode_node(seg)?);
  }
  let zero_count = seg.u16()? as usize;
  let mut zeros = Vec::with_capacity(zero_count);
  for _ in 0..zero_count {
    zeros.push(seg.node_id()?);
  }
  let lookup_count = seg.u16()? as usize;
  let mut lookups = Vec::with_capacity(lookup_count);
  for _ in 0..lookup_count {
    let multiplicity = seg.node_id()?;
    let arg_count = seg.u16()? as usize;
    let mut args = Vec::with_capacity(arg_count.min(1 << 16));
    for _ in 0..arg_count {
      args.push(seg.node_id()?);
    }
    lookups.push(Lookup { multiplicity, args });
  }

  let degrees = recompute_degrees(&nodes)?;
  let check_id = |id: NodeId| -> Result<usize, String> {
    let idx = id.0 as usize;
    if idx < nodes.len() {
      Ok(idx)
    } else {
      Err(format!("node id {} out of bounds ({})", id.0, nodes.len()))
    }
  };
  let ext_degree =
    <ExtVal3 as multi_stark::p3_field::BasedVectorSpace<Val>>::DIMENSION;
  let num_lookups = lookups.len();
  let stage_2_width = multi_stark::lookup::stage2_width(
    num_lookups,
    lookup_group_size,
    ext_degree,
  );
  let num_publics = multi_stark::lookup::num_publics(ext_degree);
  for node in &nodes {
    match *node {
      Node::Public(idx) if idx as usize >= num_publics => {
        return Err(format!(
          "public index {idx} out of bounds ({num_publics})"
        ));
      },
      Node::Var(col) => {
        let width = match col.source {
          Source::Preprocessed => preprocessed_width,
          Source::Main => main_width,
          Source::Stage2 => stage_2_width,
        };
        if col.index as usize >= width {
          return Err(format!(
            "{:?} column index {} out of bounds ({width})",
            col.source, col.index
          ));
        }
      },
      _ => {},
    }
  }
  // The graph's own max degree covers only the user roots (the serialized
  // `max_constraint_degree` is the combined user + analytic-logUp value).
  let mut user_max_degree = 0u32;
  for &z in &zeros {
    user_max_degree = user_max_degree.max(degrees[check_id(z)?]);
  }
  // Verify every lookup root lies within `lookup_prefix_len`.
  let mut min_lookup_prefix_len = 0;
  for l in &lookups {
    for id in std::iter::once(l.multiplicity).chain(l.args.iter().copied()) {
      min_lookup_prefix_len = min_lookup_prefix_len.max(check_id(id)? + 1);
    }
  }
  if lookup_prefix_len < min_lookup_prefix_len {
    return Err(format!(
      "lookup_prefix_len {lookup_prefix_len} smaller than required {min_lookup_prefix_len}"
    ));
  }
  check_compiler_contexts(&nodes, &zeros, lookup_prefix_len)?;
  let mut lookup_degree = 1u64;
  for group in lookups.chunks(lookup_group_size) {
    let mut m_degs = Vec::with_capacity(group.len());
    let mut sum = 0u64;
    for l in group {
      let md = l
        .args
        .iter()
        .map(|n| u64::from(degrees[n.0 as usize]))
        .max()
        .unwrap_or(0);
      sum = sum.checked_add(md).ok_or("lookup degree overflow")?;
      m_degs.push(md);
    }
    let product_term = sum.checked_add(1).ok_or("lookup degree overflow")?;
    lookup_degree = lookup_degree.max(product_term);
    for (l, &md) in group.iter().zip(&m_degs) {
      let mult_term = u64::from(degrees[l.multiplicity.0 as usize])
        .checked_add(sum - md)
        .ok_or("lookup degree overflow")?;
      lookup_degree = lookup_degree.max(mult_term);
    }
  }
  let expected_max_degree = u64::from(user_max_degree).max(lookup_degree);
  if expected_max_degree != max_constraint_degree as u64 {
    return Err(format!(
      "max_constraint_degree {max_constraint_degree} does not match derived {expected_max_degree}"
    ));
  }
  check_quotient_fits(
    &nodes,
    &zeros,
    &lookups,
    max_constraint_degree,
    lookup_group_size,
  )?;
  let graph = ConstraintGraph {
    nodes,
    degrees,
    zeros,
    lookups,
    lookup_prefix_len,
    max_constraint_degree: user_max_degree,
  };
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
    constraint_count: zeros_plus_logup(
      zero_count,
      num_lookups,
      lookup_group_size,
      ext_degree,
    ),
    max_constraint_degree,
  })
}

/// Reject graphs multi-stark's compiler cannot produce for an Aiur key or
/// that violate `CertiFri.Stark.Admissible.constraintsPlainOk`:
/// - lookup expressions are compiled in a context that reads the preprocessed
///   and main traces only (`multi_stark::graph`, `Context::Lookup`): a public
///   value, a row selector or a stage-2 column there is a compile error. Every
///   node a lookup reaches lies in the prefix (lookup roots are inside it,
///   checked by the caller, and children precede parents), and the compiler
///   interns nothing else there, so the whole prefix is checked;
/// - every constraint root in `zeros` must lie strictly inside the plain
///   prefix (`z < plain_prefix_len(nodes)`), where `plain_prefix_len` stops at
///   the first `Node::Var(Stage2)` or `Node::Public(_)`. Because children
///   precede parents (checked by `recompute_degrees`), this enforces both that
///   no constraint root reaches a stage-2 column or public value and that no
///   unused stage-2/public node precedes a constraint root.
pub fn check_compiler_contexts(
  nodes: &[Node<Val>],
  zeros: &[NodeId],
  lookup_prefix_len: usize,
) -> Result<(), String> {
  let lookup_nodes = nodes
    .get(..lookup_prefix_len)
    .ok_or("lookup prefix exceeds the graph")?;
  for (id, node) in lookup_nodes.iter().enumerate() {
    let forbidden = match node {
      Node::Public(_) => Some("a public value"),
      Node::IsFirstRow | Node::IsLastRow | Node::IsTransition => {
        Some("a row selector")
      },
      Node::Var(col) if col.source == Source::Stage2 => {
        Some("a stage-2 column")
      },
      _ => None,
    };
    if let Some(what) = forbidden {
      return Err(format!(
        "lookup prefix node {id} reads {what}, which a lookup may not read"
      ));
    }
  }
  let plain_len = admission::plain_prefix_len(nodes);
  for z in zeros {
    if z.index() >= plain_len {
      let blocker = match nodes.get(plain_len) {
        Some(Node::Var(col)) if col.source == Source::Stage2 => {
          format!("stage-2 column {} at node {plain_len}", col.index)
        },
        Some(Node::Public(idx)) => {
          format!("public value {idx} at node {plain_len}")
        },
        _ => format!("non-plain node {plain_len}"),
      };
      return Err(format!(
        "constraint zero root {} lies at or after plain prefix length {plain_len} \
         (blocked by {blocker}), violating Admissible.constraintsPlainOk",
        z.0
      ));
    }
  }
  Ok(())
}

/// The folded constraint count: user roots + the directly-evaluated logUp
/// values (mirrors `multi_stark::lookup::logup_constraint_count`).
fn zeros_plus_logup(
  zero_count: usize,
  num_lookups: usize,
  group_size: usize,
  d: usize,
) -> usize {
  zero_count
    + multi_stark::lookup::logup_constraint_count(num_lookups, group_size, d)
}

/// A decoded key: the system and its config's construction parameters, which
/// the `System` itself doesn't expose. The pinning flag is the system's
/// `config.stage_1_pinning()`.
pub type Decoded = (System<AiurConfig>, CommitmentParameters, FriParameters);

/// Deserialize a `System<AiurConfig>` from [`to_bytes`] output, requiring that
/// every byte is consumed and that the parameters meet the security floor
/// ([`security::check`]).
pub fn from_bytes(bytes: &[u8]) -> Result<Decoded, String> {
  decode(bytes, Some(security::ShapeLimits::BINARY))
}

/// Deserialize a `System<AiurConfig>` from [`to_bytes`] output, enforcing the
/// Protocol v6 128-bit security floor for pinned keys under an explicit FRI
/// shape limit ([`security::check_with_shape_pinned`]), such as compact 8-ary
/// pinned intermediate hops (`max_log_arity <= 3`, `log_final_poly_len <= 8`,
/// `cap_height == 0`; admits `balanced` and `ultraZk`, rejects `fast`).
pub fn from_bytes_with_shape(
  bytes: &[u8],
  shape: security::ShapeLimits,
) -> Result<Decoded, String> {
  decode(bytes, Some(shape))
}

/// [`from_bytes`] without the security floor, for tests whose toy keys keep
/// recursive circuits small. A verifier must never trust a key decoded this way.
#[doc(hidden)]
pub fn from_bytes_below_floor(bytes: &[u8]) -> Result<Decoded, String> {
  decode(bytes, None)
}

fn decode(
  bytes: &[u8],
  floor: Option<security::ShapeLimits>,
) -> Result<Decoded, String> {
  let mut r = Seg { buf: bytes, pos: 0 };
  let layout_version = r.u16()?;
  if layout_version != KEY_LAYOUT_VERSION {
    return Err(format!(
      "unsupported key_layout_version {layout_version}: layout {KEY_LAYOUT_VERSION} (Protocol v6, Fp^3, pinning flag) required"
    ));
  }
  let extension_degree = r.u16()?;
  if extension_degree != EXTENSION_DEGREE {
    return Err(format!(
      "unsupported extension_degree {extension_degree}: Fp^{EXTENSION_DEGREE} required"
    ));
  }
  let fri_batching = r.u16()?;
  if fri_batching != FRI_BATCHING_TENSOR {
    return Err(format!(
      "unsupported fri_batching {fri_batching}: Tensor ({FRI_BATCHING_TENSOR}) required"
    ));
  }
  let mut vk_digest = [0u8; 32];
  vk_digest.copy_from_slice(r.take(32)?);
  let commitment_parameters = CommitmentParameters {
    log_blowup: r.u16()? as usize,
    cap_height: r.u16()? as usize,
  };
  let fri_parameters = FriParameters {
    log_final_poly_len: r.u16()? as usize,
    max_log_arity: r.u16()? as usize,
    num_queries: r.u16()? as usize,
    commit_proof_of_work_bits: r.u16()? as usize,
    query_proof_of_work_bits: r.u16()? as usize,
  };
  let pinning_flag = r.u16()?;
  if pinning_flag != STAGE_1_PINNING_REQUIRED {
    return Err(format!("bad stage-1 pinning flag {pinning_flag}: expected 1"));
  }
  if let Some(shape) = floor {
    security::check_with_shape_pinned(
      &commitment_parameters,
      &fri_parameters,
      shape,
    )?;
  } else {
    // The waiver lifts the security floor only. Proof-of-work counts above
    // the cap would abort the verifier's grinding check (`sample_bits`), and
    // `log_blowup` outside `1..=Val::TWO_ADICITY` would underflow
    // `Val::TWO_ADICITY - log_blowup` or overflow `1 << log_blowup`, so both
    // are refused here too.
    if commitment_parameters.log_blowup == 0
      || commitment_parameters.log_blowup > Val::TWO_ADICITY
    {
      return Err(format!(
        "log_blowup {} is outside 1..={}",
        commitment_parameters.log_blowup,
        Val::TWO_ADICITY
      ));
    }
    for (phase, bits) in [
      ("commit", fri_parameters.commit_proof_of_work_bits),
      ("query", fri_parameters.query_proof_of_work_bits),
    ] {
      if bits > security::MAX_PROOF_OF_WORK_BITS {
        return Err(format!(
          "{phase} proof of work of {bits} bits exceeds {}",
          security::MAX_PROOF_OF_WORK_BITS
        ));
      }
    }
  }
  let n_circuits = r.u16()? as usize;
  let max_quotient_degree = 1u128 << commitment_parameters.log_blowup;
  let mut circuits = Vec::with_capacity(n_circuits);
  for _ in 0..n_circuits {
    let circuit = decode_circuit(&mut r)?;
    let qd =
      (circuit.max_constraint_degree().max(2) - 1).next_power_of_two() as u128;
    if qd > max_quotient_degree {
      return Err(format!(
        "max_constraint_degree {} (quotient_degree {qd}) exceeds blowup budget 2^{}",
        circuit.max_constraint_degree(),
        commitment_parameters.log_blowup
      ));
    }
    circuits.push(circuit);
  }
  let computed_vk_digest = compute_vk_digest::<Val, ExtVal3>(&circuits);
  if vk_digest != computed_vk_digest {
    return Err(
      "vk_digest mismatch: serialized header digest does not match decoded circuits"
        .into(),
    );
  }
  let preprocessed_commit = match r.u8()? {
    0 => None,
    1 => {
      let n = r.u16()? as usize;
      let mut caps = Vec::with_capacity(n.min(1 << 16));
      for _ in 0..n {
        let mut d = [0u8; 32];
        d.copy_from_slice(r.take(32)?);
        caps.push(d);
      }
      // `Commitment::from` asserts a power-of-two root count; check it first
      // so a malformed key is an error, not an abort. The exact count is
      // checked against the parameters and heights below.
      if !n.is_power_of_two() {
        return Err(format!(
          "preprocessed commitment has {n} roots, not a power of two"
        ));
      }
      Some(Commitment::from(caps))
    },
    t => return Err(format!("bad Option tag {t}")),
  };
  // A circuit's preprocessed matrix is the `k`-th committed one, `k` its rank
  // among the circuits that have one: the in-circuit verifier reads it by slot,
  // multi-stark by rank, and the two agree only on keys in that form.
  let mut preprocessed_indices = Vec::with_capacity(n_circuits);
  let mut ranked = 0usize;
  for (ci, circuit) in circuits.iter().enumerate() {
    let v = r.u16()?;
    let has_prep = circuit.preprocessed_height > 0;
    preprocessed_indices.push(if v == NO_PREP_INDEX {
      if has_prep {
        return Err(format!(
          "circuit {ci} has preprocessed_height {} but no preprocessed index",
          circuit.preprocessed_height
        ));
      }
      None
    } else {
      if !has_prep {
        return Err(format!(
          "circuit {ci} has preprocessed index {v} but zero preprocessed_height"
        ));
      }
      if v as usize != ranked {
        return Err(format!(
          "preprocessed index {v} is not the circuit's rank {ranked}"
        ));
      }
      ranked += 1;
      Some(v as usize)
    });
  }
  match (&preprocessed_commit, ranked > 0) {
    (Some(commit), true) => {
      let max_prep_log = circuits
        .iter()
        .filter(|c| c.preprocessed_height > 0)
        .map(|c| c.preprocessed_height.ilog2() as usize)
        .max()
        .unwrap_or(0);
      let max_prep_lde_log = max_prep_log
        .checked_add(commitment_parameters.log_blowup)
        .ok_or("preprocessed LDE log height overflow")?;
      let shift =
        u32::try_from(commitment_parameters.cap_height.min(max_prep_lde_log))
          .map_err(|_overflow| "preprocessed cap root count overflow")?;
      let expected_roots = 1usize
        .checked_shl(shift)
        .ok_or("preprocessed cap root count overflow")?;
      if commit.roots().len() != expected_roots {
        return Err(format!(
          "preprocessed commitment has {} roots, expected {expected_roots}",
          commit.roots().len()
        ));
      }
    },
    (None, false) => {},
    (Some(_), false) => {
      return Err(
        "preprocessed commitment present with no preprocessed circuits".into(),
      );
    },
    (None, true) => {
      return Err(format!(
        "missing preprocessed commitment for {ranked} preprocessed circuits"
      ));
    },
  }
  r.done("vk")?;
  let budget = admission::row_budget_for_params(
    &circuits,
    commitment_parameters,
    fri_parameters,
  );
  let system = System {
    config: AiurConfig::new(commitment_parameters, fri_parameters)
      .with_stage_1_pinning(true)
      .with_batch_row_budget(Some(budget)),
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64: [0u8; 64],
  };
  Ok((system, commitment_parameters, fri_parameters))
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::{
    expr::Expr, p3_matrix::dense::RowMajorMatrix, system::CircuitInputs,
  };

  /// Protocol v6 default 128-bit parameters (`2, 128, 0, 20`).
  fn floor_parameters() -> (CommitmentParameters, FriParameters) {
    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 128,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
    };
    (cp, fp)
  }

  /// Two circuits: a constrained one with a lookup, and a preprocessed table
  /// with a grouped lookup, so the record and trailer paths are covered.
  fn test_system(
    cp: CommitmentParameters,
    fp: FriParameters,
  ) -> System<AiurConfig> {
    System::new(
      AiurConfig::new(cp, fp).with_stage_1_pinning(true),
      test_inputs(),
    )
    .0
  }

  fn test_inputs() -> Vec<CircuitInputs<Val>> {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let one = Expr::constant(Val::ONE);
    vec![
      CircuitInputs {
        main_width: 2,
        constraints: vec![x.clone() * x.clone() - y.clone()],
        lookups: vec![Lookup::pull(one.clone(), vec![one.clone(), x, y])],
        ..Default::default()
      },
      CircuitInputs {
        main_width: 1,
        preprocessed: Some(RowMajorMatrix::new_col(
          (0..4).map(Val::from_u32).collect(),
        )),
        lookups: vec![
          Lookup::push(Expr::main(0), vec![one.clone(), Expr::preprocessed(0)]),
          Lookup::push(Expr::main(0), vec![one, Expr::preprocessed(0)]),
        ],
        lookup_group_size: 2,
        ..Default::default()
      },
    ]
  }

  fn encoded() -> Vec<u8> {
    let (cp, fp) = floor_parameters();
    to_bytes(&test_system(cp, fp), cp, fp)
  }

  #[test]
  fn round_trips() {
    let bytes = encoded();
    let (system, cp, fp) = from_bytes(&bytes).expect("decode");
    assert_eq!(to_bytes(&system, cp, fp), bytes);
    let fresh = test_system(cp, fp);
    assert_eq!(fresh.circuits.len(), system.circuits.len());
    for (a, b) in fresh.circuits.iter().zip(&system.circuits) {
      assert_eq!(a.graph.nodes, b.graph.nodes);
      assert_eq!(a.graph.zeros, b.graph.zeros);
      assert_eq!(a.main_width, b.main_width);
      assert_eq!(a.preprocessed_width, b.preprocessed_width);
      assert_eq!(a.preprocessed_height, b.preprocessed_height);
      assert_eq!(a.lookup_group_size, b.lookup_group_size);
      assert_eq!(a.stage_2_width, b.stage_2_width);
      assert_eq!(a.num_publics, b.num_publics);
      assert_eq!(a.constraint_count, b.constraint_count);
    }
  }

  /// A preprocessed index must be the circuit's rank among the circuits that
  /// have one: the in-circuit verifier reads by slot, multi-stark by rank.
  #[test]
  fn rejects_non_canonical_preprocessed_indices() {
    let (cp, fp) = floor_parameters();
    let mut system = test_system(cp, fp);
    let k = system
      .preprocessed_indices
      .iter()
      .position(Option::is_some)
      .expect("a circuit with a preprocessed matrix");
    system.preprocessed_indices[k] = Some(1);
    let err = from_bytes(&to_bytes(&system, cp, fp))
      .err()
      .expect("accepted a preprocessed index other than its rank");
    assert!(err.contains("rank"), "{err}");
  }

  #[test]
  fn rejects_trailing_bytes() {
    let mut bytes = encoded();
    bytes.push(0);
    assert!(from_bytes(&bytes).is_err(), "accepted trailing data");
    assert!(from_bytes_below_floor(&bytes).is_err());
  }

  /// Records carry no length prefix, so full consumption and read bounds are
  /// the malformation guards: every truncation must be rejected.
  #[test]
  fn rejects_truncation() {
    let bytes = encoded();
    for len in 0..bytes.len() {
      assert!(from_bytes(&bytes[..len]).is_err(), "accepted {len} bytes");
    }
  }

  /// Offset of the 8 u16 LE commitment/FRI parameters and pinning flag (after
  /// 6-byte protocol header + 32-byte vk_digest).
  const PARAM_HEADER_OFFSET: usize = 38;

  /// Field index of the stage-1 pinning flag in the parameter header.
  const PINNING_FIELD: usize = 7;

  #[test]
  fn pinning_flag_round_trips_and_is_checked() {
    let (cp, fp) = floor_parameters();
    let pinned = System::new(
      AiurConfig::new(cp, fp).with_stage_1_pinning(true),
      test_inputs(),
    )
    .0;
    let bytes = to_bytes(&pinned, cp, fp);
    let (system, cp, fp) = from_bytes(&bytes).expect("decode pinned key");
    assert!(system.config.stage_1_pinning());
    assert_eq!(
      system.config.batch_row_budget(),
      Some(admission::row_budget(&system.circuits))
    );
    assert_eq!(to_bytes(&system, cp, fp), bytes);
    let off = PARAM_HEADER_OFFSET + 2 * PINNING_FIELD;
    assert_eq!(bytes[off..off + 2], [1, 0]);

    for flag in [0u16, 2, 255, u16::MAX] {
      let mut bad = bytes.clone();
      bad[off..off + 2].copy_from_slice(&flag.to_le_bytes());
      let err = from_bytes_below_floor(&bad)
        .err()
        .expect("accepted a pinning flag other than 1");
      assert!(err.contains("pinning flag"), "{err}");
    }

    // The flag seeds the transcript: the unpinned key of the same circuits
    // builds another challenger seed, and carries no row budgets.
    let mut unpinned = bytes;
    unpinned[off..off + 2].copy_from_slice(&0u16.to_le_bytes());
    assert!(from_bytes(&unpinned).is_err());
    let plain = System::new(AiurConfig::new(cp, fp), test_inputs()).0;
    assert_eq!(unpinned, to_bytes(&plain, cp, fp));
    assert!(!plain.config.stage_1_pinning());
    assert_eq!(plain.config.batch_row_budget(), None);
    assert_ne!(plain.config.challenger_seed(), system.config.challenger_seed());
  }

  /// The parameter header fields are u16 LE starting at `PARAM_HEADER_OFFSET`.
  fn with_header(field: usize, value: u16) -> Vec<u8> {
    let mut bytes = encoded();
    let off = PARAM_HEADER_OFFSET + 2 * field;
    bytes[off..off + 2].copy_from_slice(&value.to_le_bytes());
    bytes
  }

  /// A key of the v6 layout: version `6` and seven parameters, the pinning
  /// flag absent.
  fn legacy_v6_layout() -> Vec<u8> {
    let mut bytes = encoded();
    bytes[0..2].copy_from_slice(&6u16.to_le_bytes());
    let flag = PARAM_HEADER_OFFSET + 2 * PINNING_FIELD;
    bytes.drain(flag..flag + 2);
    bytes
  }

  #[test]
  fn rejects_the_v6_key_layout() {
    let bytes = legacy_v6_layout();
    let err = from_bytes(&bytes).err().expect("accepted a v6-layout key");
    assert!(err.contains("key_layout_version"), "{err}");
    assert!(from_bytes_below_floor(&bytes).is_err());
    // Read as layout 7, its circuit count would be taken for the flag.
    let mut relabeled = bytes;
    relabeled[0..2].copy_from_slice(&KEY_LAYOUT_VERSION.to_le_bytes());
    assert!(from_bytes(&relabeled).is_err());
  }

  #[test]
  fn rejects_v5_fp2_horner_and_forged_vk_digest() {
    // Reject a key layout other than 7 (including the v6 layout, and legacy v5
    // keys starting with log_blowup 1..4).
    for v in [0u16, 1, 2, 3, 4, 5, 6, 8] {
      let mut bytes = encoded();
      bytes[0..2].copy_from_slice(&v.to_le_bytes());
      let err =
        from_bytes(&bytes).err().expect("accepted wrong key_layout_version");
      assert!(err.contains("key_layout_version"), "{err}");
      assert!(from_bytes_below_floor(&bytes).is_err());
    }
    // Reject extension_degree != 3 (no Fp^2 downgrade!).
    for d in [1u16, 2, 4] {
      let mut bytes = encoded();
      bytes[2..4].copy_from_slice(&d.to_le_bytes());
      let err =
        from_bytes(&bytes).err().expect("accepted wrong extension_degree");
      assert!(err.contains("extension_degree"), "{err}");
      assert!(from_bytes_below_floor(&bytes).is_err());
    }
    // Reject fri_batching != 1 (no Horner downgrade!).
    for b in [0u16, 2] {
      let mut bytes = encoded();
      bytes[4..6].copy_from_slice(&b.to_le_bytes());
      let err = from_bytes(&bytes).err().expect("accepted wrong fri_batching");
      assert!(err.contains("fri_batching"), "{err}");
      assert!(from_bytes_below_floor(&bytes).is_err());
    }
    // Reject tampered vk_digest.
    let mut bytes = encoded();
    bytes[6] ^= 1;
    let err = from_bytes(&bytes).err().expect("accepted tampered vk_digest");
    assert!(err.contains("vk_digest"), "{err}");
    assert!(from_bytes_below_floor(&bytes).is_err());
  }

  #[test]
  fn rejects_keys_below_the_security_floor() {
    // (field, value): log_blowup 0, log_blowup 1 (with 128 queries -> 78b Johnson),
    // 100 queries (retired v5 default, 115.5b Johnson < 128b), 113 queries (127.9b Johnson),
    // 5 query PoW bits with 128 queries (127.2b Johnson < 128b), and 33 commit PoW bits.
    for (field, value) in [(0, 0), (0, 1), (4, 100), (4, 113), (6, 5), (5, 33)]
    {
      let bytes = with_header(field, value);
      let error = from_bytes(&bytes).err().expect("accepted a weak key");
      assert!(
        error.contains("floor")
          || error.contains("outside")
          || error.contains("exceeds"),
        "{error}"
      );
      // The waiver decodes the same bytes, for tests only, except proof of
      // work above the cap and invalid log_blowup, which it refuses too.
      if (field, value) == (5, 33) || (field, value) == (0, 0) {
        assert!(from_bytes_below_floor(&bytes).is_err());
      } else {
        from_bytes_below_floor(&bytes).unwrap();
      }
    }
    // Stronger parameters than the floor decode.
    from_bytes(&with_header(4, 130)).unwrap();
    from_bytes(&with_header(5, 16)).unwrap();
  }

  #[test]
  fn rejects_out_of_bounds_node_ids() {
    let (cp, fp) = floor_parameters();
    let mut system = test_system(cp, fp);
    let bad_id =
      NodeId(u32::try_from(system.circuits[0].graph.nodes.len()).unwrap() + 5);
    system.circuits[0].graph.zeros[0] = bad_id;
    let bytes = to_bytes(&system, cp, fp);
    let err = from_bytes(&bytes).err().expect("accepted out-of-bounds zero id");
    assert!(err.contains("out of bounds"), "{err}");

    let mut system = test_system(cp, fp);
    system.circuits[0].graph.nodes[0] = Node::Neg(NodeId(0));
    let bytes = to_bytes(&system, cp, fp);
    let err =
      from_bytes(&bytes).err().expect("accepted non-topological child id");
    assert!(err.contains("out of topological order"), "{err}");
  }

  /// Build raw wire bytes for a minimal 1-circuit verifying key with caller-chosen
  /// node records (after the global header and circuit metadata).
  fn raw_single_circuit_vk(
    main_width: u16,
    max_constraint_degree: u16,
    nodes_raw: &[(u8, &[u8])],
    zeros: &[u16],
  ) -> Vec<u8> {
    let (cp, fp) = floor_parameters();
    let mut buf = Vec::new();
    let put_u16 = |b: &mut Vec<u8>, v: usize| {
      push_u16(b, v, "test", "field").unwrap();
    };
    let put_u32 = |b: &mut Vec<u8>, v: usize| {
      push_u32(b, v, "test", "field").unwrap();
    };
    put_u16(&mut buf, usize::from(KEY_LAYOUT_VERSION));
    put_u16(&mut buf, usize::from(EXTENSION_DEGREE));
    put_u16(&mut buf, usize::from(FRI_BATCHING_TENSOR));
    let digest_offset = buf.len();
    buf.extend_from_slice(&[0u8; 32]);
    for v in [
      cp.log_blowup,
      cp.cap_height,
      fp.log_final_poly_len,
      fp.max_log_arity,
      fp.num_queries,
      fp.commit_proof_of_work_bits,
      fp.query_proof_of_work_bits,
      usize::from(STAGE_1_PINNING_REQUIRED),
      1usize, // n_circuits
    ] {
      put_u16(&mut buf, v);
    }
    let circuit_offset = buf.len();
    put_u16(&mut buf, usize::from(main_width));
    put_u16(&mut buf, 0); // preprocessed_width
    put_u32(&mut buf, 0); // preprocessed_height
    put_u16(&mut buf, usize::from(max_constraint_degree));
    buf.push(1); // lookup_group_size
    put_u16(&mut buf, nodes_raw.len());
    put_u16(&mut buf, 0); // lookup_prefix_len
    for &(tag, payload) in nodes_raw {
      buf.push(tag);
      buf.extend_from_slice(payload);
    }
    put_u16(&mut buf, zeros.len());
    for &z in zeros {
      put_u16(&mut buf, usize::from(z));
    }
    put_u16(&mut buf, 0); // lookup_count
    // If the circuit decodes cleanly, populate its real canonical vk_digest so
    // valid-circuit boundary tests pass the vk_digest check.
    let mut probe = Seg { buf: &buf[circuit_offset..], pos: 0 };
    if let Ok(circ) = decode_circuit(&mut probe) {
      let digest = compute_vk_digest::<Val, ExtVal3>(&[circ]);
      buf[digest_offset..digest_offset + 32].copy_from_slice(&digest);
    }
    buf.push(0); // preprocessed_commit = None
    buf.extend_from_slice(&NO_PREP_INDEX.to_le_bytes());
    buf
  }

  #[test]
  fn rejects_degree_overflow_in_mul_dag() {
    // 1 variable (degree 1) followed by 32 squarings reaches degree 2^32,
    // which must fail with overflow rather than wrapping/panicking.
    let mut payloads: Vec<[u8; 4]> = Vec::new();
    let var_payload = 0u16.to_le_bytes();
    for i in 0..32u16 {
      let mut p = [0u8; 4];
      p[..2].copy_from_slice(&i.to_le_bytes());
      p[2..].copy_from_slice(&i.to_le_bytes());
      payloads.push(p);
    }
    let mut nodes_raw: Vec<(u8, &[u8])> = vec![(12, &var_payload)]; // Var(Main, Current, 0)
    for p in &payloads {
      nodes_raw.push((8, p.as_slice())); // Mul(i, i)
    }
    let bytes = raw_single_circuit_vk(1, 1, &nodes_raw, &[32]);
    let err = from_bytes(&bytes).err().expect("accepted degree-overflow DAG");
    assert!(err.contains("overflow"), "{err}");
    let err = from_bytes_below_floor(&bytes)
      .err()
      .expect("below_floor accepted degree-overflow DAG");
    assert!(err.contains("overflow"), "{err}");
  }

  #[test]
  fn rejects_non_canonical_constants() {
    // Tag 1 (ConstBig) must strictly encode values in (u16::MAX, Val::ORDER_U64).
    for bad in [
      0u64,
      1,
      u64::from(u16::MAX),
      Val::ORDER_U64,
      Val::ORDER_U64 + 1,
      u64::MAX,
    ] {
      let payload = bad.to_le_bytes();
      let bytes = raw_single_circuit_vk(1, 1, &[(1, &payload)], &[]);
      let err = from_bytes(&bytes)
        .err()
        .unwrap_or_else(|| panic!("accepted non-canonical ConstBig {bad}"));
      assert!(err.contains("non-canonical"), "{bad}: {err}");
      assert!(from_bytes_below_floor(&bytes).is_err());
    }
    // Canonical ConstBig boundary values decode and round-trip identically.
    for good in [u64::from(u16::MAX) + 1, Val::ORDER_U64 - 1] {
      let payload = good.to_le_bytes();
      let bytes = raw_single_circuit_vk(1, 1, &[(1, &payload)], &[]);
      let (sys, cp, fp) = from_bytes(&bytes)
        .unwrap_or_else(|e| panic!("rejected canonical ConstBig {good}: {e}"));
      assert_eq!(to_bytes(&sys, cp, fp), bytes);
    }
  }

  #[test]
  fn rejects_invalid_var_public_degree_and_preprocessed_metadata() {
    // Out-of-bounds Main var (index 1 with main_width 1).
    let idx1 = 1u16.to_le_bytes();
    let bytes = raw_single_circuit_vk(1, 1, &[(12, &idx1)], &[]);
    let err = from_bytes(&bytes).err().expect("accepted OOB Main var");
    assert!(err.contains("out of bounds"), "{err}");

    // Out-of-bounds Preprocessed var (index 0 with preprocessed_width 0).
    let idx0 = 0u16.to_le_bytes();
    let bytes = raw_single_circuit_vk(1, 1, &[(10, &idx0)], &[]);
    let err = from_bytes(&bytes).err().expect("accepted OOB Preprocessed var");
    assert!(err.contains("out of bounds"), "{err}");

    // Out-of-bounds Stage2 var (stage_2_width = 3 for 0 lookups, ext_degree 3).
    let idx3 = 3u16.to_le_bytes();
    let bytes = raw_single_circuit_vk(1, 1, &[(14, &idx3)], &[]);
    let err = from_bytes(&bytes).err().expect("accepted OOB Stage2 var");
    assert!(err.contains("out of bounds"), "{err}");

    // Out-of-bounds Public (num_publics = 12 for ext_degree 3).
    let pub12 = [12u8];
    let bytes = raw_single_circuit_vk(1, 1, &[(2, &pub12)], &[]);
    let err = from_bytes(&bytes).err().expect("accepted OOB Public");
    assert!(err.contains("out of bounds"), "{err}");

    // Mismatched max_constraint_degree (claims 2 when derived is 1).
    let bytes = raw_single_circuit_vk(1, 2, &[(12, &idx0)], &[0]);
    let err =
      from_bytes(&bytes).err().expect("accepted wrong max_constraint_degree");
    assert!(err.contains("max_constraint_degree"), "{err}");

    // Preprocessed commitment mismatches ranked > 0 or has extra cap roots.
    let (cp, fp) = floor_parameters();
    let mut system = test_system(cp, fp);
    system.preprocessed_commit = None;
    let err = from_bytes(&to_bytes(&system, cp, fp))
      .err()
      .expect("accepted missing preprocessed commit");
    assert!(err.contains("missing preprocessed commitment"), "{err}");

    let mut system = test_system(cp, fp);
    let root = system.preprocessed_commit.as_ref().unwrap().roots()[0];
    system.preprocessed_commit = Some(Commitment::from(vec![root, root]));
    let err = from_bytes(&to_bytes(&system, cp, fp))
      .err()
      .expect("accepted extra preprocessed cap roots");
    assert!(err.contains("roots"), "{err}");

    let mut system = test_system(cp, fp);
    system.preprocessed_indices[1] = None;
    let err = from_bytes(&to_bytes(&system, cp, fp))
      .err()
      .expect("accepted missing preprocessed index for preprocessed circuit");
    assert!(err.contains("preprocessed_height"), "{err}");
  }

  /// A preprocessed-commitment root count that is not a power of two (0, or
  /// 2^32 truncated to 0, or 3) used to reach `MerkleCap`'s assertion and
  /// abort; it must be an error, through
  /// both decoders.
  #[test]
  fn rejects_malformed_preprocessed_root_count_without_panicking() {
    let bytes = encoded();
    // Trailer: flag (1) + root count (2) + one 32-byte root + two u16 indices.
    let trailer = bytes.len() - (1 + 2 + 32 + 2 * 2);
    assert_eq!(bytes[trailer], 1, "preprocessed commit flag");
    let root = &bytes[trailer + 3..trailer + 35];
    let indices = &bytes[trailer + 35..];
    for n in [0u16, 3, 5] {
      let mut bad = bytes[..=trailer].to_vec();
      bad.extend_from_slice(&n.to_le_bytes());
      for _ in 0..n {
        bad.extend_from_slice(root);
      }
      bad.extend_from_slice(indices);
      let err =
        from_bytes(&bad).err().expect("accepted a malformed root count");
      assert!(err.contains("roots"), "{n}: {err}");
      let err = from_bytes_below_floor(&bad)
        .err()
        .expect("below_floor accepted a malformed root count");
      assert!(err.contains("roots"), "{n}: {err}");
    }
    // A power-of-two count other than the expected one is still refused.
    let mut bad = bytes[..=trailer].to_vec();
    bad.extend_from_slice(&2u16.to_le_bytes());
    bad.extend_from_slice(root);
    bad.extend_from_slice(root);
    bad.extend_from_slice(indices);
    let err = from_bytes(&bad).err().expect("accepted 2 roots for cap 0");
    assert!(err.contains("roots"), "{err}");
  }

  /// The below-floor decoder still refuses proof-of-work counts above
  /// the cap, which would abort the verifier's grinding check.
  #[test]
  fn below_floor_refuses_excessive_proof_of_work() {
    for (field, value) in [(5, 33u16), (6, 33), (5, u16::MAX), (6, 64)] {
      let bytes = with_header(field, value);
      let err = from_bytes_below_floor(&bytes)
        .err()
        .unwrap_or_else(|| panic!("accepted field {field} = {value}"));
      assert!(err.contains("exceeds"), "{err}");
      assert!(from_bytes(&bytes).is_err());
    }
  }

  /// The below-floor decoder bounds `log_blowup` to `1..=Val::TWO_ADICITY`
  /// so `Val::TWO_ADICITY - log_blowup` and `1 << log_blowup` cannot panic.
  #[test]
  fn below_floor_refuses_invalid_log_blowup() {
    for bad in [0u16, 33, 64, u16::MAX] {
      let bytes = with_header(0, bad);
      let err = from_bytes_below_floor(&bytes)
        .err()
        .unwrap_or_else(|| panic!("accepted log_blowup = {bad}"));
      assert!(err.contains("log_blowup"), "{bad}: {err}");
      assert!(from_bytes(&bytes).is_err());
    }
    for good in [1u16, 32] {
      let bytes = with_header(0, good);
      let (_, cp, _) = from_bytes_below_floor(&bytes)
        .unwrap_or_else(|e| panic!("rejected log_blowup = {good}: {e}"));
      assert_eq!(cp.log_blowup, usize::from(good));
    }
  }

  /// Lookup expressions may read only the preprocessed and main traces
  /// (multi-stark's `Context::Lookup`); constraint roots may not reach stage 2.
  #[test]
  fn rejects_graphs_the_compiler_forbids() {
    let (cp, fp) = floor_parameters();
    let base = test_system(cp, fp);
    let prefix_var = base.circuits[0].graph.nodes
      [..base.circuits[0].graph.lookup_prefix_len]
      .iter()
      .position(|n| matches!(n, Node::Var(c) if c.source == Source::Main))
      .expect("a main-trace variable in circuit 0's lookup prefix");
    let stage2 = Node::Var(ColRef {
      source: Source::Stage2,
      offset: RowOffset::Current,
      index: 0,
    });
    for replacement in [
      Node::Public(0),
      Node::IsFirstRow,
      Node::IsLastRow,
      Node::IsTransition,
      stage2,
    ] {
      let mut system = test_system(cp, fp);
      system.circuits[0].graph.nodes[prefix_var] = replacement;
      // A self-consistent key: its digest covers the changed graph.
      system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
      let err = from_bytes(&to_bytes(&system, cp, fp))
        .err()
        .unwrap_or_else(|| panic!("accepted {replacement:?} in a lookup"));
      assert!(err.contains("lookup prefix"), "{replacement:?}: {err}");
    }
    // A constraint root reading a stage-2 column.
    let idx0 = 0u16.to_le_bytes();
    let bytes = raw_single_circuit_vk(1, 1, &[(14, &idx0)], &[0]);
    let err =
      from_bytes(&bytes).err().expect("accepted stage 2 in a constraint");
    assert!(err.contains("stage-2"), "{err}");
    assert!(from_bytes_below_floor(&bytes).is_err());
    // Stage 2 reached through an operation, two levels down.
    let mul = [0u8, 0, 0, 0]; // Mul(0, 0)
    let neg = [1u8, 0]; // Neg(1)
    let bytes =
      raw_single_circuit_vk(1, 2, &[(14, &idx0), (8, &mul), (9, &neg)], &[2]);
    let err = from_bytes(&bytes).err().expect("accepted reachable stage 2");
    assert!(err.contains("stage-2"), "{err}");
    // Finding 30: `Public(_)` inside `zeros` (directly or reached through an op)
    // and any unused `Public(_)` or `Stage2` node placed before a `zeros` root
    // MUST be rejected under `Admissible.constraintsPlainOk`.
    let pub0 = [0u8];
    let bytes = raw_single_circuit_vk(1, 0, &[(2, &pub0)], &[0]);
    let err =
      from_bytes(&bytes).err().expect("accepted Public(0) directly in zeros");
    assert!(err.contains("public value 0"), "{err}");
    assert!(err.contains("constraintsPlainOk"), "{err}");
    assert!(from_bytes_below_floor(&bytes).is_err());

    let bytes = raw_single_circuit_vk(
      1,
      1,
      &[(12, &idx0), (2, &pub0), (8, &[0, 0, 1, 0])],
      &[2],
    );
    let err = from_bytes(&bytes)
      .err()
      .expect("accepted Public(0) reached through Mul in zeros");
    assert!(err.contains("public value 0"), "{err}");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused `Public(0)` placed at node 0 before a plain zero root at node 1.
    let bytes = raw_single_circuit_vk(1, 1, &[(2, &pub0), (12, &idx0)], &[1]);
    let err = from_bytes(&bytes)
      .err()
      .expect("accepted unused Public(0) before plain zero root");
    assert!(err.contains("public value 0"), "{err}");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused `Stage2(0)` placed at node 0 before a plain zero root at node 1.
    let bytes = raw_single_circuit_vk(1, 1, &[(14, &idx0), (12, &idx0)], &[1]);
    let err = from_bytes(&bytes)
      .err()
      .expect("accepted unused Stage2(0) before plain zero root");
    assert!(err.contains("stage-2"), "{err}");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // An honest key, selectors in constraints, and plain zero roots placed
    // strictly before any unused trailing non-plain node still decode.
    from_bytes(&encoded()).unwrap();
    let bytes = raw_single_circuit_vk(
      1,
      2,
      &[(12, &idx0), (3, &[]), (8, &[0, 0, 1, 0])],
      &[2],
    );
    from_bytes(&bytes).unwrap();
    let bytes = raw_single_circuit_vk(1, 1, &[(12, &idx0), (2, &pub0)], &[0]);
    from_bytes(&bytes).unwrap();
  }

  #[test]
  fn rejects_unsupported_structural_header_parameters() {
    // Field 1: cap_height != 0; field 2: log_final_poly_len != 0;
    // field 3: max_log_arity != 1.
    for (field, value, needle) in [
      (1, 1, "cap_height"),
      (1, u16::MAX, "cap_height"),
      (2, 1, "log_final_poly_len"),
      (2, u16::MAX, "log_final_poly_len"),
      (3, 0, "max_log_arity"),
      (3, 2, "max_log_arity"),
      // Field 7, the stage-1 pinning flag: 0 and 1 decode (a key with 0 is
      // proved in batches of one shard, `pinning_flag_round_trips_and_is_checked`),
      // anything else is rejected.
      (7, 2, "pinning flag"),
    ] {
      let bytes = with_header(field, value);
      let err = from_bytes(&bytes)
        .err()
        .unwrap_or_else(|| panic!("accepted field {field} = {value}"));
      assert!(err.contains(needle), "{err}");
    }
  }

  #[test]
  fn below_floor_validates_nonzero_cap_height_against_preprocessed_lde_height()
  {
    // Preprocessed trace height 2 (log 1) with log_blowup 2 has LDE height 8
    // (log 3), so cap_height 2 (> max_prep_log = 1) commits 4 roots and
    // cap_height 3 commits 8 roots.
    for (cap_height, expected_roots) in [(2usize, 4usize), (3, 8)] {
      let cp = CommitmentParameters { log_blowup: 2, cap_height };
      let (_, fp) = floor_parameters();
      let (mut system, _) = System::new(
        AiurConfig::new(cp, fp).with_stage_1_pinning(true),
        [CircuitInputs {
          main_width: 1,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 2])),
          ..Default::default()
        }],
      );
      assert_eq!(
        system.preprocessed_commit.as_ref().unwrap().roots().len(),
        expected_roots
      );
      let bytes = to_bytes(&system, cp, fp);
      assert!(from_bytes(&bytes).is_err());
      let (decoded, dcp, dfp) =
        from_bytes_below_floor(&bytes).expect("below_floor rejected valid cap");
      assert_eq!(to_bytes(&decoded, dcp, dfp), bytes);

      // Truncating to 2 roots (the unblown height cap) must be rejected.
      let root = system.preprocessed_commit.as_ref().unwrap().roots()[0];
      system.preprocessed_commit = Some(Commitment::from(vec![root; 2]));
      let err = from_bytes_below_floor(&to_bytes(&system, cp, fp))
        .err()
        .expect("accepted wrong preprocessed cap root count");
      assert!(err.contains("roots"), "{err}");
    }
  }

  #[test]
  fn try_to_bytes_named_reports_exact_u16_overflow_circuit_and_fields() {
    let (cp, fp) = floor_parameters();
    let mut system = test_system(cp, fp);
    let names = vec!["Prog::small".to_owned(), "Prog::huge_chip".to_owned()];

    // Valid system: try_to_bytes_named matches to_bytes bit-for-bit.
    let bytes = try_to_bytes_named(&system, cp, fp, Some(&names))
      .expect("valid system must serialize");
    assert_eq!(bytes, to_bytes(&system, cp, fp));

    // Overflow circuit[1]'s node count and NodeId past u16::MAX (65535).
    let huge = &mut system.circuits[1];
    huge.graph.nodes = vec![Node::Const(Val::ZERO); 70_000];
    huge.graph.zeros.push(NodeId(69_999));

    let err = try_to_bytes_named(&system, cp, fp, Some(&names))
      .expect_err("overflowing circuit must fail wire limit check");
    assert!(err.contains("circuit[1] (Prog::huge_chip)"), "{err}");
    assert!(err.contains("nodes=70000 > 65535"), "{err}");
    assert!(err.contains("NodeId=69999 > 65535"), "{err}");
  }

  #[test]
  fn rejects_quotient_degree_exceeding_log_blowup() {
    // Circuit with max_constraint_degree = 6 => quotient_degree = 8.
    // Under default floor log_blowup = 2 (max quotient_degree = 4), this passes
    // check_quotient_fits and vk_digest yet violates quotient_degree <= 2^log_blowup!
    let idx0 = 0u16.to_le_bytes();
    let mul00 = [0u8, 0, 0, 0]; // deg 2
    let mul11 = [1u8, 0, 1, 0]; // deg 4
    let mul21 = [2u8, 0, 1, 0]; // deg 6
    let bytes = raw_single_circuit_vk(
      1,
      6,
      &[(12, &idx0), (8, &mul00), (8, &mul11), (8, &mul21)],
      &[3],
    );
    let err = from_bytes(&bytes)
      .err()
      .expect("from_bytes accepted quotient_degree 8 > 2^2");
    assert!(err.contains("exceeds blowup budget"), "{err}");
    let err_bf = from_bytes_below_floor(&bytes)
      .err()
      .expect("from_bytes_below_floor accepted quotient_degree 8 > 2^2");
    assert!(err_bf.contains("exceeds blowup budget"), "{err_bf}");

    // Raising log_blowup to 3 (2^3 = 8 >= 8) passes from_bytes_below_floor.
    let mut bytes_b3 = bytes.clone();
    // Header layout: version(2) + ext(2) + batching(2) + digest(32) = 38.
    // Field 0 = log_blowup (bytes 38..40).
    bytes_b3[38..40].copy_from_slice(&3u16.to_le_bytes());
    from_bytes_below_floor(&bytes_b3)
      .expect("quotient_degree 8 <= 2^3 must pass from_bytes_below_floor");

    // Positive boundary at floor log_blowup = 2: max_constraint_degree = 5 =>
    // quotient_degree = 4 <= 2^2 passes both from_bytes and from_bytes_below_floor.
    let mul20 = [2u8, 0, 0, 0]; // deg 5 (deg 4 * deg 1)
    let bytes_d5 = raw_single_circuit_vk(
      1,
      5,
      &[(12, &idx0), (8, &mul00), (8, &mul11), (8, &mul20)],
      &[3],
    );
    from_bytes(&bytes_d5)
      .expect("quotient_degree 4 <= 2^2 must pass from_bytes");
  }

  /// Finding 18A regression: `from_bytes_with_shape` decodes pinned (`stage_1_pinning = 1`)
  /// keys, so it MUST reject `COMPACT_400KB_FAST` `(4, 8, 3, 62, 0, 24)` while accepting
  /// `COMPACT_400KB_BALANCED` `(4, 8, 3, 58, 0, 28)` (setting `L = 8`, `C(8,2) = 28` row
  /// budget) and `ULTRA_COMPACT_400KB_ZK` `(4, 8, 3, 55, 0, 30)` (setting `L = 10`,
  /// `C(10,2) = 45` row budget).
  #[test]
  fn from_bytes_with_shape_rejects_pinned_fast_and_enforces_preset_row_budgets()
  {
    let wide =
      security::ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };
    let encode_pinned_preset = |(lb, lfp, mla, q, cpow, qpow): (
      usize,
      usize,
      usize,
      usize,
      usize,
      usize,
    )| {
      let cp = CommitmentParameters { log_blowup: lb, cap_height: 0 };
      let fp = FriParameters {
        log_final_poly_len: lfp,
        max_log_arity: mla,
        num_queries: q,
        commit_proof_of_work_bits: cpow,
        query_proof_of_work_bits: qpow,
      };
      let system = System::new(
        AiurConfig::new(cp, fp).with_stage_1_pinning(true),
        [CircuitInputs {
          main_width: 3,
          constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
          ..Default::default()
        }],
      )
      .0;
      to_bytes(&system, cp, fp)
    };

    // Pinned COMPACT_400KB_FAST MUST be rejected by from_bytes_with_shape.
    let fast_bytes = encode_pinned_preset(security::EP1_FAST_PRESET);
    let err = from_bytes_with_shape(&fast_bytes, wide)
      .err()
      .expect("from_bytes_with_shape accepted pinned COMPACT_400KB_FAST");
    assert!(err.contains("compact400KBFast"), "{err}");

    // Pinned COMPACT_400KB_BALANCED MUST be accepted with L = 8 (C(8,2) = 28).
    let balanced_bytes = encode_pinned_preset(security::EP1_BALANCED_PRESET);
    let (balanced_sys, _, _) =
      from_bytes_with_shape(&balanced_bytes, wide).expect("balanced pinned");
    let balanced_budget =
      balanced_sys.config.batch_row_budget().expect("balanced pinned budget");
    assert_eq!(balanced_budget.rows, admission::ROUND_BUDGET / 28);
    assert_eq!(
      balanced_budget.rows,
      admission::rows_budget_for_list_size(admission::EP1_BALANCED_LIST_SIZE)
    );

    // Pinned ULTRA_COMPACT_400KB_ZK MUST be accepted with L = 10 (C(10,2) = 45).
    let ultra_bytes = encode_pinned_preset(security::EP1_ULTRA_ZK_PRESET);
    let (ultra_sys, _, _) =
      from_bytes_with_shape(&ultra_bytes, wide).expect("ultraZk pinned");
    let ultra_budget =
      ultra_sys.config.batch_row_budget().expect("ultraZk pinned budget");
    assert_eq!(ultra_budget.rows, admission::ROUND_BUDGET / 45);
    assert_eq!(
      ultra_budget.rows,
      admission::rows_budget_for_list_size(admission::EP1_ULTRA_ZK_LIST_SIZE)
    );

    // Binary inner preset keeps L = 5 (C(5,2) = 10).
    let binary_bytes = encode_pinned_preset((2, 0, 1, 128, 0, 20));
    let (binary_sys, _, _) = from_bytes(&binary_bytes).expect("binary pinned");
    assert_eq!(
      binary_sys.config.batch_row_budget().unwrap().rows,
      admission::ROWS_BUDGET
    );
  }
}
