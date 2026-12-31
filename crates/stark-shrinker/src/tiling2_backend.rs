//! Parallel CPU + CUDA backend for `AiurLowering::LeanTiling2V1`
//! (`ix-tiling-v2-layout-1` exports from `MultiStark`'s `tiling_export2`,
//! supporting `1..=MAX_AIUR_HOPS` (`1..=8`) recursion chains).
//!
//! Supports BOTH tiling2 export shapes:
//! - **Option B (Mixed compact, e.g. 4 circuits):** periodic narrow shard(s) +
//!   optional wide unit(s) (such as `Blake3::g_function` /
//!   `Blake3::compress_channel_carrier`) + compact map/ROM tables
//!   (`narrow_circuits`, `wide_units`, `compact_circuits`).
//! - **Option C (`SingleCircuit`, 1 circuit):** horizontally packed
//!   `single_circuit` with zero `active_col` overhead on full-height shards.
//!
//! Features:
//! - Rayon-parallelized witness packing across shard instances, wide-unit rows,
//!   and compact map/ROM tables, dropping intermediate witness traces before
//!   proving starts.
//! - `lookup_group_size = 3` by default (reducing stage-2 accumulator columns
//!   3x while staying well within `lb = 4` degree bounds).
//! - Unified CPU + CUDA streaming proving (`prove_stage_1_streaming` +
//!   `prove_committed` for final outer proofs, and `prove_stage_1_streaming` +
//!   `prove_one_shard` for intermediate `stage_1_pinning` hops) via
//!   `GoldilocksBlake3V6Config::with_device` and
//!   `GoldilocksBlake3V6ZkConfig::with_options`, NVMe disk spilling
//!   (`--spill-dir` / `IX_SHRINK_SPILL_DIR`, wired to `with_disk_spill` /
//!   `set_spill_dir`), and `ProverKeyCache`.
//! - Compact pinned outer VK verification (`Tiling2PinnedVkVerifier`) loading
//!   serialized `v6` / `v6-zk` verifying keys directly at verify time without
//!   rebuilding `2^23`-row fixed-trace LDEs or Merkle trees.

use crate::{
  breakdown::{self, ProofBreakdown},
  compact_codec,
  envelope::ShrinkMode,
  params::OuterFriParams,
};
use aiur::{
  Execution,
  field::NativeField,
  trace::{
    Matrix as TraceMatrix, Trace, TraceArtifact, TracePlan,
    stark::wide::{WideOuterProof, min_outer_log_height},
  },
};
use multi_stark::{
  batch::{BatchPreamble, BatchProof},
  cache::ProverKeyCache,
  config::ProofConfig,
  expr::{ColRef, Expr, RowOffset, Source},
  graph::{ConstraintGraph, Node, NodeId},
  lookup::{
    Lookup, MAX_LOOKUP_GROUP, logup_constraint_count, num_publics, stage2_width,
  },
  p3_adapter::{
    domain_blake3::Blake3Domain, fri_batching::FriBatching,
    zk::ZK_RANDOMIZER_WIDTH,
  },
  p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField},
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  pinning::BatchPins,
  system::{
    Circuit, CircuitInputs, ProverKey, SharedCircuitInputs, System,
    compute_vk_digest, compute_vk_digest_with_domain,
  },
  types::{
    Commitment, CommitmentParameters, ExtVal3, FriParameters,
    GoldilocksBlake3V6Config, GoldilocksBlake3V6ZkConfig, Val,
  },
  witness::{PreparedWitness, TraceGenerator, TraceSource},
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use serde_json::Value;
use std::{
  borrow::Borrow,
  hash::{Hash, Hasher},
  path::PathBuf,
  sync::Arc,
};

/// Format tag emitted by `tiling_export2 --goldilocks`.
pub const TILING_V2_LAYOUT_FORMAT: &str = "ix-tiling-v2-layout-1";

/// Binary magic for `IXTLFX01` fixed-matrix blocks.
pub const FIXED_MAGIC: &[u8; 8] = b"IXTLFX01";

const CALL_TAG: u64 = 1;
const ROM_TAG: u64 = 2;
/// Must match `Aiur.Tiling.chunkStride` (`2 ^ 32`, `Aiur/Aiur/Tiling/Shape.lean:269`).
const CHUNK_STRIDE: u64 = 1 << 32;
const MAX_BATCH_ROWS: u64 = 1u64 << 39;

/// Default logUp grouping factor for `LeanTiling2V1` circuits (`k = 3`).
pub const DEFAULT_TILING2_LOOKUP_GROUP_SIZE: usize = 3;

const NO_PREP_INDEX: u16 = u16::MAX;

// ════════════════════════════════════════════════════════════════════════════
// Minimal claim-shape descriptor for O(1) pinned-VK verification
// ════════════════════════════════════════════════════════════════════════════

/// Compact public claim template extracted from `ix-tiling-v2-layout-1`,
/// allowing a pinned-VK verifier to reconstruct the exact narrow claim rows
/// from the 16 public words without loading `LAYOUT.json` or `FIXED.bin`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Tiling2ClaimShape {
  /// Narrow shard width `W` (e.g. `8` for Option B/C, or `20` unchunked).
  pub shard_width: usize,
  /// Zero-payload request template rows (`[bus_code, (root_key?), 0...]`).
  pub request_template: Vec<Vec<u64>>,
}

impl Tiling2ClaimShape {
  /// Build a [`Tiling2ClaimShape`] from parsed `Val` template rows.
  pub fn from_vals(
    shard_width: usize,
    request: &[Vec<Val>],
  ) -> Result<Self, String> {
    if request.is_empty() {
      return Err(
        "tiling2 claim shape requires at least one request row".into(),
      );
    }
    let request_template = request
      .iter()
      .map(|row| row.iter().map(|v| v.as_canonical_u64()).collect())
      .collect();
    Ok(Self { shard_width, request_template })
  }

  /// Primary `(word0, word1)` header bound into `shrinker_vk_digest`.
  /// Safely returns `(0, 0)` on an empty template (use [`Self::validate`] to
  /// reject malformed templates).
  pub fn entry_header_words(&self) -> (u64, u64) {
    match self.request_template.first() {
      Some(row0) => {
        (row0.first().copied().unwrap_or(0), row0.get(1).copied().unwrap_or(0))
      },
      None => (0, 0),
    }
  }

  /// Validate that `self` has canonical Goldilocks template words (`< Val::ORDER_U64`),
  /// nonzero pairwise-distinct `bus_code`s, uniform chunk `root_key`s, and
  /// deterministically encodes a 16-word public statement without error.
  pub fn validate(&self) -> Result<(), String> {
    if self.request_template.is_empty() {
      return Err(
        "tiling2 claim shape request_template must be non-empty".into(),
      );
    }
    for (ri, row) in self.request_template.iter().enumerate() {
      for (ci, &word) in row.iter().enumerate() {
        if word >= Val::ORDER_U64 {
          return Err(format!(
            "tiling2 claim shape request_template[{ri}][{ci}] = {word} reaches Goldilocks modulus"
          ));
        }
      }
    }
    self.encode_claims(&[Val::ZERO; 16])?;
    Ok(())
  }

  /// Deterministically encode the 16 public Goldilocks arguments into the
  /// exact narrow claim row(s) expected by the `LeanTiling2V1` circuit,
  /// enforcing nonzero pairwise-distinct `bus_code`s and uniform chunk
  /// `root_key`s (aligned with `OuterCompact.tiling2EncodeClaims`).
  pub fn encode_claims(&self, args: &[Val]) -> Result<Vec<Vec<Val>>, String> {
    if self.request_template.is_empty() {
      return Err("empty tiling2 request_template".into());
    }
    let w = self.shard_width;
    if self.request_template.len() == 1 && args.len() < w {
      let tmpl = &self.request_template[0];
      if tmpl.len() < 1 + args.len() {
        return Err(format!(
          "unchunked tiling2 request template len {} too short for {} args",
          tmpl.len(),
          args.len()
        ));
      }
      let bus_code = tmpl[0];
      if bus_code == 0 {
        return Err(
          "unchunked tiling2 request_template[0] bus_code must be nonzero"
            .into(),
        );
      }
      if bus_code >= Val::ORDER_U64 {
        return Err(format!(
          "unchunked tiling2 request_template[0] bus_code {bus_code} reaches Goldilocks modulus"
        ));
      }
      let mut row = Vec::with_capacity(tmpl.len());
      row.push(Val::from_u64(bus_code));
      row.extend_from_slice(args);
      row.resize(tmpl.len(), Val::ZERO);
      Ok(vec![row])
    } else {
      if w < 4 {
        return Err(format!("chunked tiling2 shard width {w} < 4"));
      }
      if self.request_template.len() > 4 {
        return Err(format!(
          "chunked tiling2 request_template len {} exceeds outerBounds.claims (4)",
          self.request_template.len()
        ));
      }
      let per = w - 2;
      let chunks: Vec<&[Val]> = args.chunks(per).collect();
      if chunks.len() != self.request_template.len() {
        return Err(format!(
          "chunked tiling2 claim count {} != template count {} (args={}, W={w})",
          chunks.len(),
          self.request_template.len(),
          args.len()
        ));
      }
      let expected_root_key = if self.request_template[0].len() == w {
        self.request_template[0][1]
      } else {
        return Err(format!(
          "chunked tiling2 request_template[0] len {} != shard width {w}",
          self.request_template[0].len()
        ));
      };
      let mut seen_bus_codes = FxHashSet::default();
      let mut out = Vec::with_capacity(chunks.len());
      for (c, (chunk, tmpl)) in
        chunks.iter().zip(&self.request_template).enumerate()
      {
        if tmpl.len() != w {
          return Err(format!(
            "chunked tiling2 request_template[{c}] len {} != shard width {w}",
            tmpl.len()
          ));
        }
        let bus_code = tmpl[0];
        if bus_code == 0 {
          return Err(format!(
            "chunked tiling2 request_template[{c}] bus_code must be nonzero"
          ));
        }
        if bus_code >= Val::ORDER_U64 {
          return Err(format!(
            "chunked tiling2 request_template[{c}] bus_code {bus_code} reaches Goldilocks modulus"
          ));
        }
        if !seen_bus_codes.insert(bus_code) {
          return Err(format!(
            "chunked tiling2 request_template[{c}] duplicates bus_code {bus_code}"
          ));
        }
        let root_key = tmpl[1];
        if root_key >= Val::ORDER_U64 {
          return Err(format!(
            "chunked tiling2 request_template[{c}] root_key {root_key} reaches Goldilocks modulus"
          ));
        }
        if root_key != expected_root_key {
          return Err(format!(
            "chunked tiling2 request_template[{c}] root_key {root_key} != expected root_key {expected_root_key}"
          ));
        }
        let mut row = Vec::with_capacity(w);
        row.push(Val::from_u64(bus_code));
        row.push(Val::from_u64(root_key));
        row.extend_from_slice(chunk);
        row.resize(w, Val::ZERO);
        out.push(row);
      }
      Ok(out)
    }
  }
}

// ════════════════════════════════════════════════════════════════════════════
// `ix-tiling-v2-layout-1` parser (Option B MixedCompact + Option C SingleCircuit)
// ════════════════════════════════════════════════════════════════════════════

#[derive(Clone, Copy, Debug)]
enum V2Term {
  Lin(Val, usize),
  Prod(Val, usize, usize),
}

#[derive(Clone, Debug)]
enum V2Slot {
  Column(usize),
  Sum { k: Val, terms: Vec<V2Term> },
  Key,
  Invocation,
}

#[derive(Clone, Debug)]
enum V2Lane {
  Empty,
  Gate { qm: Val, q: [Val; 4], qc: Val, cells: [Option<usize>; 4] },
  Msg { ts: u64, mk: Val, mc: Val, cells: [Option<usize>; 4] },
}

#[derive(Clone, Debug)]
enum V2Row {
  Gate {
    lanes: Vec<V2Lane>,
    spans: Vec<(usize, usize)>,
  },
  Message {
    ts: u64,
    mk: Val,
    mc: Val,
    receive_key: bool,
    cells: Vec<Option<usize>>,
  },
}

impl V2Row {
  fn cell(&self, j: usize) -> Option<usize> {
    match self {
      Self::Gate { lanes, .. } => match &lanes[j / 4] {
        V2Lane::Empty => None,
        V2Lane::Gate { cells, .. } | V2Lane::Msg { cells, .. } => cells[j % 4],
      },
      Self::Message { cells, .. } => cells[j],
    }
  }
}

#[derive(Clone, Debug)]
struct V2Template {
  slots: Vec<V2Slot>,
  rows: Vec<V2Row>,
}

#[derive(Clone, Copy, Debug)]
enum V2WideNode {
  Const(Val),
  Var(usize),
  Add(usize, usize),
  Sub(usize, usize),
  Mul(usize, usize),
  Neg(usize),
}

#[derive(Clone, Debug)]
struct V2WideGraph {
  width: usize,
  fixed_width: usize,
  nodes: Vec<V2WideNode>,
  lookups: Vec<(usize, Vec<usize>)>,
}

#[derive(Clone, Debug)]
struct V2CircuitMeta {
  chip: String,
  unroll_stages: Option<usize>,
  wide_width: usize,
  wide_graph: Option<V2WideGraph>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompactKind {
  Maps,
  Roms,
}

#[derive(Clone, Debug)]
struct CompactMeta {
  kind: CompactKind,
  main_width: usize,
  fixed_width: usize,
  rows: usize,
}

#[derive(Clone, Debug)]
struct ParsedCircuit {
  main_width: usize,
  fixed_width: usize,
  constraints: Vec<Expr<Val>>,
  lookups: Vec<Lookup<Expr<Val>>>,
}

#[derive(Clone, Debug)]
struct WideUnitSpec {
  chip: String,
  key_base: u64,
  cap: usize,
  circuit: ParsedCircuit,
  eval_graph: V2WideGraph,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConstituentKind {
  Shard { shard_index: usize },
  CompactMap,
  CompactRom,
}

#[derive(Clone, Debug)]
struct Constituent {
  kind: ConstituentKind,
  rows: usize,
  main_offset: usize,
  main_width: usize,
  fixed_offset: usize,
  active_col: Option<usize>,
}

/// Option C: single horizontally packed `num_circuits == 1` layout.
#[derive(Clone, Debug)]
struct SingleCircuitSpec {
  rows: usize,
  main_width: usize,
  fixed_width: usize,
  constituents: Vec<Constituent>,
  circuit: ParsedCircuit,
}

/// Option B: multi-circuit mixed compact layout (`narrow_circuits` + `wide_units`
/// + `compact_circuits`).
#[derive(Clone, Debug)]
struct MixedCompactSpec {
  narrow_circuits: Vec<ParsedCircuit>,
  wide_units: Vec<WideUnitSpec>,
  compact_circuits: Vec<ParsedCircuit>,
}

#[derive(Clone, Debug)]
enum Tiling2LayoutKind {
  SingleCircuit(SingleCircuitSpec),
  MixedCompact(MixedCompactSpec),
}

/// Parsed `ix-tiling-v2-layout-1` layout supporting both Option B (4-circuit
/// mixed compact) and Option C (1-circuit `SingleCircuit`).
#[derive(Clone, Debug)]
pub struct Tiling2Layout {
  shard_width: usize,
  shards: usize,
  shard_fixed_width: usize,
  caps: Vec<usize>,
  places: usize,
  ids_per_shard: u64,
  bound: u64,
  request: Vec<Vec<Val>>,
  code_to_bus: FxHashMap<u64, (u64, u64, bool)>,
  bus_to_code: FxHashMap<(u64, u64), (u64, bool)>,
  circuits: Vec<V2CircuitMeta>,
  templates: Vec<V2Template>,
  compact: Vec<CompactMeta>,
  artifact_blake3: Option<String>,
  kind: Tiling2LayoutKind,
}

impl Tiling2Layout {
  /// Optional 64-char hex BLAKE3 digest of the `.ixa` artifact pinned in
  /// `ix-tiling-v2-layout-1`.
  pub fn artifact_blake3(&self) -> Option<&str> {
    self.artifact_blake3.as_deref()
  }

  /// Whether this layout is Option C (`SingleCircuit`, 1 circuit) or Option B
  /// (`MixedCompact`, multi-circuit).
  pub const fn is_single_circuit(&self) -> bool {
    matches!(self.kind, Tiling2LayoutKind::SingleCircuit(_))
  }

  pub const fn shard_width(&self) -> usize {
    self.shard_width
  }

  pub const fn shards(&self) -> usize {
    self.shards
  }

  pub const fn places(&self) -> usize {
    self.places
  }

  pub const fn bound(&self) -> u64 {
    self.bound
  }

  /// Extract the compact [`Tiling2ClaimShape`] for pinned-VK verification.
  pub fn claim_shape(&self) -> Result<Tiling2ClaimShape, String> {
    Tiling2ClaimShape::from_vals(self.shard_width, &self.request)
  }

  fn parsed_circuits(&self) -> Vec<&ParsedCircuit> {
    match &self.kind {
      Tiling2LayoutKind::SingleCircuit(sc) => vec![&sc.circuit],
      Tiling2LayoutKind::MixedCompact(mc) => mc
        .narrow_circuits
        .iter()
        .chain(mc.wide_units.iter().map(|wu| &wu.circuit))
        .chain(mc.compact_circuits.iter())
        .collect(),
    }
  }

  /// Compile the same lookup groups as the transparent tiling backend without
  /// loading any fixed data. CircuitInputs::compile_graph only reads the
  /// preprocessed width. These zero-row matrices never reach the prover.
  pub(crate) fn v7_shape_inputs(
    &self,
    lookup_group_size: usize,
    log_blowup: usize,
  ) -> impl Iterator<Item = CircuitInputs<Val>> + '_ {
    self.parsed_circuits().into_iter().map(move |pc| {
      let mut input = CircuitInputs {
        main_width: pc.main_width,
        preprocessed: Some(RowMajorMatrix::new(Vec::new(), pc.fixed_width)),
        constraints: pc.constraints.clone(),
        ext_constraints: Vec::new(),
        lookups: pc.lookups.clone(),
        lookup_group_size: 1,
      };
      input.lookup_group_size =
        choose_lookup_group_size(&input, lookup_group_size, log_blowup, false);
      input
    })
  }

  /// Rebuild `SharedCircuitInputs` from this layout's parsed circuits reusing
  /// already-allocated `Arc<RowMajorMatrix<Val>>` preprocessed tables (zero copy).
  #[cfg(feature = "cuda")]
  pub(crate) fn shared_circuit_inputs_with_preps(
    &self,
    lookup_group_sizes: &[usize],
    preps: &[Option<Arc<RowMajorMatrix<Val>>>],
  ) -> Result<Vec<SharedCircuitInputs<Val>>, String> {
    let parsed = self.parsed_circuits();
    if parsed.len() != lookup_group_sizes.len() || parsed.len() != preps.len() {
      return Err(format!(
        "tiling2 shared circuit rebuild mismatch: {} circuits, {} group sizes, {} preps",
        parsed.len(),
        lookup_group_sizes.len(),
        preps.len()
      ));
    }
    Ok(
      parsed
        .into_iter()
        .zip(lookup_group_sizes.iter().copied())
        .zip(preps.iter().cloned())
        .map(|((pc, lookup_group_size), preprocessed)| SharedCircuitInputs {
          inputs: CircuitInputs {
            main_width: pc.main_width,
            preprocessed: None,
            constraints: pc.constraints.clone(),
            ext_constraints: Vec::new(),
            lookups: pc.lookups.clone(),
            lookup_group_size,
          },
          preprocessed,
        })
        .collect(),
    )
  }

  /// Parse a `tiling_export2 --goldilocks` JSON layout (`ix-tiling-v2-layout-1`).
  pub fn parse(bytes: &[u8]) -> Result<Self, String> {
    let root: Value = serde_json::from_slice(bytes)
      .map_err(|e| format!("failed to parse tiling2 layout JSON: {e}"))?;
    let fmt = root["format"]
      .as_str()
      .ok_or("tiling2 layout missing string \"format\"")?;
    if fmt != TILING_V2_LAYOUT_FORMAT {
      return Err(format!(
        "unexpected tiling2 layout format {fmt:?} (expected {TILING_V2_LAYOUT_FORMAT:?})"
      ));
    }
    let expected_modulus = Val::ORDER_U64.to_string();
    if root["modulus"].as_str() != Some(expected_modulus.as_str()) {
      return Err(format!(
        "tiling2 layout modulus {:?} is not Goldilocks ({expected_modulus})",
        root["modulus"]
      ));
    }
    if let Some(field_val) = root.get("field")
      && field_val.as_str() != Some("goldilocks")
    {
      return Err(format!(
        "tiling2 layout field {field_val} is not \"goldilocks\""
      ));
    }
    let bound =
      root["bound"].as_u64().ok_or("tiling2 layout missing u64 bound")?;
    let shard_width = natural(&root["width"], "layout.width")?;
    if shard_width < 8 || !shard_width.is_multiple_of(4) {
      return Err(format!(
        "tiling2 shard width {shard_width} must be a multiple of 4 and >= 8"
      ));
    }
    let shards = natural(&root["shards"], "layout.shards")?;
    if shards == 0 {
      return Err("tiling2 shards must be positive".into());
    }
    let shard_fixed_width =
      natural(&root["fixed_width"], "layout.fixed_width")?;
    let places = natural(&root["places"], "layout.places")?;
    let ids_per_shard = root["ids_per_shard"]
      .as_u64()
      .ok_or("tiling2 layout missing u64 ids_per_shard")?;
    let caps: Vec<usize> = root["caps"]
      .as_array()
      .ok_or("tiling2 layout missing caps array")?
      .iter()
      .map(|x| natural(x, "caps"))
      .collect::<Result<_, _>>()?;

    let mut code_to_bus: FxHashMap<u64, (u64, u64, bool)> =
      FxHashMap::default();
    let mut bus_to_code: FxHashMap<(u64, u64), (u64, bool)> =
      FxHashMap::default();
    for (bi, b) in root["buses"]
      .as_array()
      .ok_or("tiling2 layout missing buses array")?
      .iter()
      .enumerate()
    {
      let arr = b.as_array().ok_or_else(|| format!("bus {bi} not array"))?;
      if arr.len() != 4 {
        return Err(format!(
          "bus {bi} must have 4 elements [tag, sub, code, lane]"
        ));
      }
      let tag = scalar(&arr[0], "bus.tag")?.as_canonical_u64();
      let sub = scalar(&arr[1], "bus.sub")?.as_canonical_u64();
      let code = scalar(&arr[2], "bus.code")?.as_canonical_u64();
      let lane = arr[3]
        .as_bool()
        .ok_or_else(|| format!("bus {bi} missing bool lane"))?;
      if code_to_bus.insert(code, (tag, sub, lane)).is_some() {
        return Err(format!("duplicate bus code {code}"));
      }
      if bus_to_code.insert((tag, sub), (code, lane)).is_some() {
        return Err(format!("duplicate bus ({tag}, {sub})"));
      }
    }

    let request: Vec<Vec<Val>> = root["request"]
      .as_array()
      .ok_or("tiling2 layout missing request array")?
      .iter()
      .map(|row| {
        row
          .as_array()
          .ok_or("tiling2 request entry not array")?
          .iter()
          .map(|x| scalar(x, "request"))
          .collect::<Result<Vec<_>, _>>()
      })
      .collect::<Result<Vec<_>, _>>()?;
    if request.is_empty() {
      return Err("tiling2 request array must be non-empty".into());
    }

    let raw_circuits = root["circuits"]
      .as_array()
      .ok_or("tiling2 layout missing circuits array")?;
    let raw_templates = root["templates"]
      .as_array()
      .ok_or("tiling2 layout missing templates array")?;
    if raw_circuits.len() != caps.len() || raw_templates.len() != caps.len() {
      return Err(format!(
        "tiling2 mismatch: {} circuits, {} templates, {} caps",
        raw_circuits.len(),
        raw_templates.len(),
        caps.len()
      ));
    }

    let mut circuits = Vec::with_capacity(raw_circuits.len());
    for (ci, c) in raw_circuits.iter().enumerate() {
      let chip = c["chip"]
        .as_str()
        .ok_or_else(|| format!("tiling2 circuit {ci} missing chip name"))?
        .to_owned();
      let unroll = c["unroll"].as_bool().unwrap_or(false);
      let unroll_stages = if unroll {
        let s = natural(&c["stages"], "circuit.stages")?;
        if s == 0 {
          return Err(format!("unrolled circuit {chip} has 0 stages"));
        }
        Some(s)
      } else {
        None
      };
      let wide_width = natural(&c["wide"]["width"], "circuit.wide.width")?;
      let wide_graph =
        if unroll { Some(parse_v2_wide_graph(&c["wide"])?) } else { None };
      circuits.push(V2CircuitMeta {
        chip,
        unroll_stages,
        wide_width,
        wide_graph,
      });
    }

    let mut templates = Vec::with_capacity(raw_templates.len());
    for (ti, t) in raw_templates.iter().enumerate() {
      templates
        .push(parse_v2_template(t, shard_width).map_err(|e| {
          format!("template {ti} ({}): {e}", circuits[ti].chip)
        })?);
    }

    let sum_places: usize = templates
      .iter()
      .zip(&caps)
      .try_fold(0usize, |acc, (t, &cap)| {
        acc.checked_add(cap.checked_mul(t.rows.len())?)
      })
      .ok_or("tiling2 places overflow")?;
    if sum_places != places {
      return Err(format!(
        "tiling2 places mismatch: sum(cap * template.rows)={sum_places} != places={places}"
      ));
    }
    let sum_caps = u64::try_from(caps.iter().sum::<usize>())
      .map_err(|e| format!("caps sum overflow: {e}"))?;
    if sum_caps != ids_per_shard {
      return Err(format!(
        "tiling2 ids_per_shard mismatch: sum(caps)={sum_caps} != ids_per_shard={ids_per_shard}"
      ));
    }

    let raw_compact = root["compact"]
      .as_array()
      .ok_or("tiling2 layout missing compact array")?;
    let mut compact = Vec::with_capacity(raw_compact.len());
    for (ci, desc) in raw_compact.iter().enumerate() {
      let n_fixed = natural(&desc["n_fixed"], "compact.n_fixed")?;
      let main_width = natural(&desc["main_width"], "compact.main_width")?;
      let fixed_width = natural(&desc["fixed_width"], "compact.fixed_width")?;
      let rows = natural(&desc["rows"], "compact.rows")?;
      if fixed_width != n_fixed + 3 {
        return Err(format!(
          "compact[{ci}] fixed_width ({fixed_width}) != n_fixed + 3 ({})",
          n_fixed + 3
        ));
      }
      let kind = if n_fixed == shard_width - 1 && main_width == 1 {
        CompactKind::Maps
      } else if n_fixed == 1 && main_width == shard_width - 1 {
        CompactKind::Roms
      } else {
        return Err(format!(
          "compact[{ci}] unrecognized shape (n_fixed={n_fixed}, main_width={main_width}, W={shard_width})"
        ));
      };
      compact.push(CompactMeta { kind, main_width, fixed_width, rows });
    }

    let kind = if let Some(sc) =
      root.get("single_circuit").filter(|v| v.is_object())
    {
      let num_circuits =
        natural(&sc["num_circuits"], "single_circuit.num_circuits")?;
      if num_circuits != 1 {
        return Err(format!(
          "single_circuit.num_circuits must be 1, got {num_circuits}"
        ));
      }
      let rows = natural(&sc["rows"], "single_circuit.rows")?;
      if rows == 0 || !rows.is_power_of_two() {
        return Err(format!(
          "single_circuit.rows ({rows}) must be a positive power of two"
        ));
      }
      if u64::try_from(rows).is_ok_and(|r| r > MAX_BATCH_ROWS) {
        return Err(format!(
          "single_circuit.rows ({rows}) exceeds Goldilocks depth bound 2^39"
        ));
      }
      let main_width = natural(&sc["main_width"], "single_circuit.main_width")?;
      let fixed_width =
        natural(&sc["fixed_width"], "single_circuit.fixed_width")?;
      let num_constraints =
        natural(&sc["num_constraints"], "single_circuit.num_constraints")?;
      let num_lookups =
        natural(&sc["num_lookups"], "single_circuit.num_lookups")?;
      let raw_constituents = sc["constituents"]
        .as_array()
        .ok_or("single_circuit missing constituents array")?;
      let mut constituents = Vec::with_capacity(raw_constituents.len());
      let mut expected_m_off = 0usize;
      let mut expected_f_off = 0usize;
      let mut expected_shard = 0usize;
      for (idx, c) in raw_constituents.iter().enumerate() {
        let c_rows = natural(&c["rows"], "constituent.rows")?;
        let m_off = natural(&c["main_offset"], "constituent.main_offset")?;
        let m_w = natural(&c["main_width"], "constituent.main_width")?;
        let f_off = natural(&c["fixed_offset"], "constituent.fixed_offset")?;
        let f_w = natural(&c["fixed_width"], "constituent.fixed_width")?;
        let active_col = match c.get("active_col") {
          Some(v) if !v.is_null() => {
            Some(natural(v, "constituent.active_col")?)
          },
          _ => None,
        };
        if c_rows > rows {
          return Err(format!(
            "constituent {idx} rows ({c_rows}) exceeds packed rows ({rows})"
          ));
        }
        if m_off != expected_m_off || f_off != expected_f_off {
          return Err(format!(
            "constituent {idx} offset mismatch: got (m={m_off}, f={f_off}), expected (m={expected_m_off}, f={expected_f_off})"
          ));
        }
        let needs_act = c_rows < rows;
        match (needs_act, active_col) {
          (true, Some(ac)) if ac == f_off + f_w => {},
          (false, None) => {},
          _ => {
            return Err(format!(
              "constituent {idx} active_col {active_col:?} disagrees with rows={c_rows} vs packed_rows={rows}"
            ));
          },
        }
        let c_kind = match c["kind"].as_str() {
          Some("shard") => {
            let shard_index = natural(&c["index"], "shard.index")?;
            if shard_index != expected_shard {
              return Err(format!(
                "shard constituent {idx} index {shard_index} != expected {expected_shard}"
              ));
            }
            // Accept both full-height shards (`c_rows == rows`, Phase 4.1b fix
            // with zero active_col) and legacy `c_rows == places` exports.
            if (c_rows != rows && c_rows != places)
              || m_w != shard_width
              || f_w != shard_fixed_width
            {
              return Err(format!(
                "shard constituent {idx} shape ({c_rows} x {m_w} main, {f_w} fixed) disagrees with layout (places={places}, packed={rows}, W={shard_width}, fw={shard_fixed_width})"
              ));
            }
            expected_shard += 1;
            ConstituentKind::Shard { shard_index }
          },
          Some("compact") => {
            let ci = natural(&c["index"], "compact.index")?;
            let meta = compact.get(ci).ok_or_else(|| {
              format!("compact constituent {idx} index {ci} out of range")
            })?;
            if c_rows != meta.rows
              || m_w != meta.main_width
              || f_w != meta.fixed_width
            {
              return Err(format!(
                "compact constituent {idx} disagrees with compact[{ci}] metadata"
              ));
            }
            match c["compact_kind"].as_str() {
              Some("maps") => ConstituentKind::CompactMap,
              Some("roms") => ConstituentKind::CompactRom,
              other => {
                return Err(format!(
                  "compact constituent {idx} unsupported compact_kind {other:?}"
                ));
              },
            }
          },
          other => {
            return Err(format!(
              "single_circuit constituent {idx} unsupported kind {other:?}"
            ));
          },
        };
        expected_m_off = expected_m_off
          .checked_add(m_w)
          .ok_or("packed main width overflow")?;
        expected_f_off = expected_f_off
          .checked_add(f_w + usize::from(needs_act))
          .ok_or("packed fixed width overflow")?;
        constituents.push(Constituent {
          kind: c_kind,
          rows: c_rows,
          main_offset: m_off,
          main_width: m_w,
          fixed_offset: f_off,
          active_col,
        });
      }
      if expected_shard != shards {
        return Err(format!(
          "single_circuit has {expected_shard} shards, expected {shards}"
        ));
      }
      if expected_m_off != main_width || expected_f_off != fixed_width {
        return Err(format!(
          "constituent widths sum to ({expected_m_off}, {expected_f_off}), expected ({main_width}, {fixed_width})"
        ));
      }
      let circuit = parse_circuit_graph(&sc["circuit"])?;
      if circuit.main_width != main_width || circuit.fixed_width != fixed_width
      {
        return Err("single_circuit graph dimensions mismatch".into());
      }
      if circuit.constraints.len() != num_constraints
        || circuit.lookups.len() != num_lookups
      {
        return Err("single_circuit constraint/lookup counts mismatch".into());
      }
      Tiling2LayoutKind::SingleCircuit(SingleCircuitSpec {
        rows,
        main_width,
        fixed_width,
        constituents,
        circuit,
      })
    } else {
      let raw_narrow = root["narrow_circuits"]
        .as_array()
        .ok_or("mixed tiling2 layout missing narrow_circuits")?;
      if raw_narrow.len() != shards {
        return Err(format!(
          "narrow_circuits len {} != shards {}",
          raw_narrow.len(),
          shards
        ));
      }
      let mut narrow_circuits = Vec::with_capacity(shards);
      for (k, v) in raw_narrow.iter().enumerate() {
        let c = parse_circuit_graph(v)?;
        if c.main_width != shard_width || c.fixed_width != shard_fixed_width {
          return Err(format!(
            "narrow_circuits[{k}] shape ({}, {}) disagrees with ({shard_width}, {shard_fixed_width})",
            c.main_width, c.fixed_width
          ));
        }
        narrow_circuits.push(c);
      }

      let mut wide_units = Vec::new();
      if let Some(raw_wide) = root.get("wide_units").and_then(Value::as_array) {
        for (wi, wu) in raw_wide.iter().enumerate() {
          let chip = wu["chip"]
            .as_str()
            .ok_or_else(|| format!("wide_units[{wi}] missing chip"))?
            .to_owned();
          let key_base = wu["key_base"]
            .as_u64()
            .ok_or_else(|| format!("wide_units[{wi}] missing u64 key_base"))?;
          let cap = natural(&wu["cap"], "wide_unit.cap")?;
          let circuit = parse_circuit_graph(&wu["circuit"])?;
          let eval_graph = parse_v2_wide_graph(&wu["circuit"])?;
          if circuit.fixed_width != 1 {
            return Err(format!(
              "wide_units[{wi}] ({chip}) fixed_width {} != 1",
              circuit.fixed_width
            ));
          }
          wide_units.push(WideUnitSpec {
            chip,
            key_base,
            cap,
            circuit,
            eval_graph,
          });
        }
      }

      let raw_compact_circuits = root["compact_circuits"]
        .as_array()
        .ok_or("mixed tiling2 layout missing compact_circuits")?;
      if raw_compact_circuits.len() != compact.len() {
        return Err(format!(
          "compact_circuits len {} != compact metadata len {}",
          raw_compact_circuits.len(),
          compact.len()
        ));
      }
      let mut compact_circuits = Vec::with_capacity(compact.len());
      for (ci, (v, meta)) in
        raw_compact_circuits.iter().zip(&compact).enumerate()
      {
        let c = parse_circuit_graph(v)?;
        if c.main_width != meta.main_width || c.fixed_width != meta.fixed_width
        {
          return Err(format!(
            "compact_circuits[{ci}] shape ({}, {}) disagrees with compact[{ci}] ({}, {})",
            c.main_width, c.fixed_width, meta.main_width, meta.fixed_width
          ));
        }
        compact_circuits.push(c);
      }
      Tiling2LayoutKind::MixedCompact(MixedCompactSpec {
        narrow_circuits,
        wide_units,
        compact_circuits,
      })
    };

    let artifact_blake3 = match root.get("artifact_blake3") {
      None | Some(Value::Null) => None,
      Some(Value::String(s)) => Some(s.to_ascii_lowercase()),
      Some(other) => {
        return Err(format!(
          "invalid artifact_blake3 field in layout: {other}"
        ));
      },
    };

    Ok(Self {
      shard_width,
      shards,
      shard_fixed_width,
      caps,
      places,
      ids_per_shard,
      bound,
      request,
      code_to_bus,
      bus_to_code,
      circuits,
      templates,
      compact,
      artifact_blake3,
      kind,
    })
  }
}

// ════════════════════════════════════════════════════════════════════════════
// `IXTLFX01` binary fixed-matrix loaders
// ════════════════════════════════════════════════════════════════════════════

/// Parse a single `IXTLFX01` block starting at `bytes[0]`, returning
/// `(matrix, bytes_consumed)`.
fn read_fixed_block_prefix(
  bytes: &[u8],
) -> Result<(RowMajorMatrix<Val>, usize), String> {
  if bytes.len() < 24 || &bytes[..8] != FIXED_MAGIC {
    return Err("fixed matrix block does not begin with IXTLFX01 magic".into());
  }
  let read_u64 = |off: usize| -> Result<usize, String> {
    let raw = u64::from_le_bytes(
      bytes[off..off + 8].try_into().expect("8-byte header word"),
    );
    usize::try_from(raw)
      .map_err(|e| format!("IXTLFX01 dimension {raw} overflows usize: {e}"))
  };
  let rows = read_u64(8)?;
  let width = read_u64(16)?;
  let cells = rows.checked_mul(width).ok_or("IXTLFX01 cell count overflow")?;
  if cells > bytes.len() - 24 {
    return Err("truncated IXTLFX01 fixed matrix block".into());
  }
  let mut values = Val::zero_vec(cells);
  let mut rest = &bytes[24..];
  for (cell_idx, dst) in values.iter_mut().enumerate() {
    let (&len_byte, tail) =
      rest.split_first().ok_or("truncated IXTLFX01 entry")?;
    if len_byte == 0 {
      rest = tail;
      continue;
    }
    let len = usize::from(len_byte);
    if len > 8 {
      return Err(format!("malformed IXTLFX01 entry at cell {cell_idx}"));
    }
    let Some((entry, next)) = tail.split_at_checked(len) else {
      return Err(format!("malformed IXTLFX01 entry at cell {cell_idx}"));
    };
    let x = match *entry {
      [b0] => u64::from(b0),
      [b0, b1] => u64::from(u16::from_le_bytes([b0, b1])),
      [b0, b1, b2] => {
        u64::from(u16::from_le_bytes([b0, b1])) | (u64::from(b2) << 16)
      },
      [b0, b1, b2, b3] => u64::from(u32::from_le_bytes([b0, b1, b2, b3])),
      [b0, b1, b2, b3, b4] => {
        u64::from(u32::from_le_bytes([b0, b1, b2, b3])) | (u64::from(b4) << 32)
      },
      [b0, b1, b2, b3, b4, b5] => {
        u64::from(u32::from_le_bytes([b0, b1, b2, b3]))
          | (u64::from(u16::from_le_bytes([b4, b5])) << 32)
      },
      [b0, b1, b2, b3, b4, b5, b6] => {
        u64::from(u32::from_le_bytes([b0, b1, b2, b3]))
          | (u64::from(u16::from_le_bytes([b4, b5])) << 32)
          | (u64::from(b6) << 48)
      },
      [b0, b1, b2, b3, b4, b5, b6, b7] => {
        u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
      },
      _ => unreachable!("len checked in 1..=8"),
    };
    if x >= Val::ORDER_U64 {
      return Err(format!(
        "IXTLFX01 entry {x} at cell {cell_idx} is not below Goldilocks modulus"
      ));
    }
    *dst = Val::from_u64(x);
    rest = next;
  }
  let used = bytes.len() - rest.len();
  Ok((RowMajorMatrix::new(values, width), used))
}

/// Read exactly one `IXTLFX01` fixed-matrix block enforcing exact EOF and
/// dimensions.
pub fn read_single_fixed_block(
  bytes: &[u8],
  expected_rows: usize,
  expected_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let (mat, used) = read_fixed_block_prefix(bytes)?;
  if used != bytes.len() {
    return Err(format!(
      "FIXED.bin has {} trailing bytes after IXTLFX01 block",
      bytes.len() - used
    ));
  }
  if mat.height() != expected_rows || mat.width() != expected_width {
    return Err(format!(
      "FIXED.bin dimensions ({} x {}) != expected ({expected_rows} x {expected_width})",
      mat.height(),
      mat.width()
    ));
  }
  Ok(mat)
}

/// Read a sequence of concatenated `IXTLFX01` blocks until exact EOF (used for
/// `tables.bin` in Option B mixed compact mode).
pub fn read_fixed_blocks(
  bytes: &[u8],
) -> Result<Vec<RowMajorMatrix<Val>>, String> {
  let mut out = Vec::new();
  let mut rest = bytes;
  while !rest.is_empty() {
    let (mat, used) = read_fixed_block_prefix(rest)?;
    out.push(mat);
    rest = &rest[used..];
  }
  Ok(out)
}

/// Loaded fixed-matrix inputs for a [`Tiling2Layout`].
pub enum Tiling2FixedMatrices {
  /// Option C (`SingleCircuit`): one `rows x fixed_width` matrix from `fixed.bin`.
  SingleCircuit(RowMajorMatrix<Val>),
  /// Option B (`MixedCompact`): shard fixed matrix (`places x shard_fixed_width`)
  /// from `fixed.bin` plus per-compact-table matrices from `tables.bin`.
  MixedCompact {
    shard_fixed: RowMajorMatrix<Val>,
    compact_fixed: Vec<RowMajorMatrix<Val>>,
  },
}

/// Stream one `IXTLFX01` block from a `BufRead` directly into a `RowMajorMatrix<Val>`
/// without holding a duplicate multi-GiB raw byte buffer in RAM. Returns `Ok(None)`
/// cleanly at EOF if `allow_eof` is true.
fn read_fixed_block_from_reader<R: std::io::BufRead>(
  r: &mut R,
  allow_eof: bool,
) -> Result<Option<RowMajorMatrix<Val>>, String> {
  let mut hdr = [0u8; 24];
  let mut filled = 0usize;
  while filled < 24 {
    let n = r
      .read(&mut hdr[filled..])
      .map_err(|e| format!("read IXTLFX01 header: {e}"))?;
    if n == 0 {
      if filled == 0 && allow_eof {
        return Ok(None);
      }
      return Err("fixed matrix block truncated before 24-byte IXTLFX01 header".into());
    }
    filled += n;
  }
  if &hdr[..8] != FIXED_MAGIC {
    return Err("fixed matrix block does not begin with IXTLFX01 magic".into());
  }
  let rows = usize::try_from(u64::from_le_bytes(hdr[8..16].try_into().unwrap()))
    .map_err(|e| format!("IXTLFX01 rows overflows usize: {e}"))?;
  let width =
    usize::try_from(u64::from_le_bytes(hdr[16..24].try_into().unwrap()))
      .map_err(|e| format!("IXTLFX01 width overflows usize: {e}"))?;
  let cells = rows.checked_mul(width).ok_or("IXTLFX01 cell count overflow")?;
  let mut values = Val::zero_vec(cells);
  let mut cell_idx = 0usize;
  while cell_idx < cells {
    let buf = r
      .fill_buf()
      .map_err(|e| format!("read IXTLFX01 body at cell {cell_idx}: {e}"))?;
    if buf.is_empty() {
      return Err(format!("truncated IXTLFX01 entry at cell {cell_idx}"));
    }
    let mut pos = 0usize;
    // Fast path while at least 9 bytes remain in `buf` (1 len byte + up to 8 payload bytes).
    while cell_idx < cells && pos + 9 <= buf.len() {
      let len_byte = buf[pos];
      if len_byte == 0 {
        pos += 1;
        cell_idx += 1;
        continue;
      }
      let len = usize::from(len_byte);
      if len > 8 {
        return Err(format!("malformed IXTLFX01 entry at cell {cell_idx}"));
      }
      let entry = &buf[pos + 1..pos + 1 + len];
      let mut tmp = [0u8; 8];
      tmp[..len].copy_from_slice(entry);
      let x = u64::from_le_bytes(tmp);
      if x >= Val::ORDER_U64 {
        return Err(format!(
          "IXTLFX01 entry {x} at cell {cell_idx} is not below Goldilocks modulus"
        ));
      }
      values[cell_idx] = Val::from_u64(x);
      pos += 1 + len;
      cell_idx += 1;
    }
    r.consume(pos);
    // Slow boundary path for the final <= 8 bytes of `buf` (or exact EOF).
    if cell_idx < cells {
      let mut lb = [0u8; 1];
      r.read_exact(&mut lb).map_err(|e| {
        format!("truncated IXTLFX01 entry at cell {cell_idx}: {e}")
      })?;
      let len = usize::from(lb[0]);
      if len == 0 {
        cell_idx += 1;
        continue;
      }
      if len > 8 {
        return Err(format!("malformed IXTLFX01 entry at cell {cell_idx}"));
      }
      let mut tmp = [0u8; 8];
      r.read_exact(&mut tmp[..len]).map_err(|e| {
        format!("malformed IXTLFX01 entry at cell {cell_idx}: {e}")
      })?;
      let x = u64::from_le_bytes(tmp);
      if x >= Val::ORDER_U64 {
        return Err(format!(
          "IXTLFX01 entry {x} at cell {cell_idx} is not below Goldilocks modulus"
        ));
      }
      values[cell_idx] = Val::from_u64(x);
      cell_idx += 1;
    }
  }
  Ok(Some(RowMajorMatrix::new(values, width)))
}

fn read_single_fixed_block_from_path(
  path: &std::path::Path,
  expected_rows: usize,
  expected_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let file = std::fs::File::open(path)
    .map_err(|e| format!("open FIXED.bin {}: {e}", path.display()))?;
  let mut reader = std::io::BufReader::with_capacity(4 * 1024 * 1024, file);
  let mat = read_fixed_block_from_reader(&mut reader, false)?
    .ok_or("empty FIXED.bin")?;
  let trailing = std::io::BufRead::fill_buf(&mut reader)
    .map_err(|e| format!("check FIXED.bin EOF: {e}"))?;
  if !trailing.is_empty() {
    return Err("FIXED.bin has trailing bytes after IXTLFX01 block".into());
  }
  if mat.height() != expected_rows || mat.width() != expected_width {
    return Err(format!(
      "FIXED.bin dimensions ({} x {}) != expected ({expected_rows} x {expected_width})",
      mat.height(),
      mat.width()
    ));
  }
  Ok(mat)
}

fn read_fixed_blocks_from_path(
  path: &std::path::Path,
) -> Result<Vec<RowMajorMatrix<Val>>, String> {
  let file = std::fs::File::open(path)
    .map_err(|e| format!("open tables.bin {}: {e}", path.display()))?;
  let mut reader = std::io::BufReader::with_capacity(4 * 1024 * 1024, file);
  let mut out = Vec::new();
  while let Some(mat) = read_fixed_block_from_reader(&mut reader, true)? {
    out.push(mat);
  }
  Ok(out)
}

impl Tiling2FixedMatrices {
  /// Stream `fixed_path` (and optional `tables_path` for Option B) directly
  /// from disk into `RowMajorMatrix<Val>` without allocating a duplicate
  /// multi-GiB raw file buffer in RAM.
  pub fn load_from_paths(
    layout: &Tiling2Layout,
    fixed_path: &std::path::Path,
    tables_path: Option<&std::path::Path>,
  ) -> Result<Self, String> {
    match &layout.kind {
      Tiling2LayoutKind::SingleCircuit(sc) => {
        let fixed =
          read_single_fixed_block_from_path(fixed_path, sc.rows, sc.fixed_width)?;
        validate_single_circuit_fixed(sc, &fixed)?;
        Ok(Self::SingleCircuit(fixed))
      },
      Tiling2LayoutKind::MixedCompact(_) => {
        let shard_fixed = read_single_fixed_block_from_path(
          fixed_path,
          layout.places,
          layout.shard_fixed_width,
        )?;
        let compact_fixed = if layout.compact.is_empty() {
          Vec::new()
        } else {
          let tp = tables_path
            .ok_or("mixed-compact tiling2 layout requires tables.bin path")?;
          let blocks = read_fixed_blocks_from_path(tp)?;
          if blocks.len() != layout.compact.len() {
            return Err(format!(
              "tables.bin has {} blocks, layout expects {} compact tables",
              blocks.len(),
              layout.compact.len()
            ));
          }
          for (i, (blk, meta)) in blocks.iter().zip(&layout.compact).enumerate()
          {
            if blk.height() != meta.rows || blk.width() != meta.fixed_width {
              return Err(format!(
                "tables.bin block {i} shape ({} x {}) != compact[{i}] ({} x {})",
                blk.height(),
                blk.width(),
                meta.rows,
                meta.fixed_width
              ));
            }
          }
          blocks
        };
        Ok(Self::MixedCompact { shard_fixed, compact_fixed })
      },
    }
  }

  /// Parse `fixed_bytes` (and `tables_bytes` for Option B) against `layout`.
  pub fn load(
    layout: &Tiling2Layout,
    fixed_bytes: &[u8],
    tables_bytes: Option<&[u8]>,
  ) -> Result<Self, String> {
    match &layout.kind {
      Tiling2LayoutKind::SingleCircuit(sc) => {
        let fixed =
          read_single_fixed_block(fixed_bytes, sc.rows, sc.fixed_width)?;
        validate_single_circuit_fixed(sc, &fixed)?;
        Ok(Self::SingleCircuit(fixed))
      },
      Tiling2LayoutKind::MixedCompact(_) => {
        let shard_fixed = read_single_fixed_block(
          fixed_bytes,
          layout.places,
          layout.shard_fixed_width,
        )?;
        let compact_fixed = if layout.compact.is_empty() {
          Vec::new()
        } else {
          let tb = tables_bytes
            .ok_or("mixed-compact tiling2 layout requires tables.bin bytes")?;
          let blocks = read_fixed_blocks(tb)?;
          if blocks.len() != layout.compact.len() {
            return Err(format!(
              "tables.bin has {} blocks, layout expects {} compact tables",
              blocks.len(),
              layout.compact.len()
            ));
          }
          for (i, (blk, meta)) in blocks.iter().zip(&layout.compact).enumerate()
          {
            if blk.height() != meta.rows || blk.width() != meta.fixed_width {
              return Err(format!(
                "tables.bin block {i} shape ({} x {}) != compact[{i}] ({} x {})",
                blk.height(),
                blk.width(),
                meta.rows,
                meta.fixed_width
              ));
            }
          }
          blocks
        };
        Ok(Self::MixedCompact { shard_fixed, compact_fixed })
      },
    }
  }
}

fn validate_single_circuit_fixed(
  sc: &SingleCircuitSpec,
  fixed: &RowMajorMatrix<Val>,
) -> Result<(), String> {
  let fw = sc.fixed_width;
  for (idx, c) in sc.constituents.iter().enumerate() {
    if let Some(ac) = c.active_col {
      for r in 0..sc.rows {
        let got = fixed.values[r * fw + ac];
        let want = if r < c.rows { Val::ONE } else { Val::ZERO };
        if got != want {
          return Err(format!(
            "FIXED.bin active_col mismatch at constituent {idx} row {r}: got {}, expected {}",
            got.as_canonical_u64(),
            want.as_canonical_u64()
          ));
        }
      }
    }
  }
  Ok(())
}

// ════════════════════════════════════════════════════════════════════════════
// JSON & template helpers (promoted from single_circuit_prove.rs)
// ════════════════════════════════════════════════════════════════════════════

fn natural(v: &Value, ctx: &str) -> Result<usize, String> {
  let n = v
    .as_u64()
    .ok_or_else(|| format!("{ctx}: expected non-negative integer, got {v}"))?;
  usize::try_from(n).map_err(|e| format!("{ctx}: {n} overflows usize: {e}"))
}

fn scalar(v: &Value, ctx: &str) -> Result<Val, String> {
  let raw = match v {
    Value::String(s) => s
      .parse::<u64>()
      .map_err(|e| format!("{ctx}: bad field literal {s:?}: {e}"))?,
    Value::Number(n) => {
      n.as_u64().ok_or_else(|| format!("{ctx}: bad field number {n}"))?
    },
    _ => return Err(format!("{ctx}: expected field element, got {v}")),
  };
  if raw >= Val::ORDER_U64 {
    return Err(format!(
      "{ctx}: field element {raw} is not below Goldilocks modulus"
    ));
  }
  Ok(Val::from_u64(raw))
}

fn parse_circuit_graph(v: &Value) -> Result<ParsedCircuit, String> {
  let width = natural(&v["width"], "circuit.width")?;
  let fixed_width = natural(&v["fixed_width"], "circuit.fixed_width")?;
  let column = |x: usize| {
    u32::try_from(x).map_err(|e| format!("column {x} overflows u32: {e}"))
  };
  let raw_nodes = v["nodes"].as_array().ok_or("circuit missing nodes array")?;
  let mut nodes: Vec<Expr<Val>> = Vec::with_capacity(raw_nodes.len());
  for (i, n) in raw_nodes.iter().enumerate() {
    let arr =
      n.as_array().ok_or_else(|| format!("graph node {i} not array"))?;
    let op = arr
      .first()
      .and_then(Value::as_str)
      .ok_or_else(|| format!("graph node {i} missing op"))?;
    let child = |k: usize| -> Result<Expr<Val>, String> {
      let idx = natural(
        arr.get(k).ok_or_else(|| {
          format!("graph node {i} ({op}) missing operand {k}")
        })?,
        "graph operand",
      )?;
      if idx >= i {
        return Err(format!(
          "graph node {i} references non-topological operand {idx}"
        ));
      }
      Ok(nodes[idx].clone())
    };
    let expr = match op {
      "const" => Expr::constant(scalar(
        arr.get(1).ok_or_else(|| format!("const node {i} missing value"))?,
        "const node",
      )?),
      "var" => {
        let x = natural(
          arr.get(1).ok_or_else(|| format!("var node {i} missing index"))?,
          "var node",
        )?;
        if x < width {
          Expr::main(column(x)?)
        } else if x < width + fixed_width {
          Expr::preprocessed(column(x - width)?)
        } else {
          return Err(format!(
            "var {x} outside {width} main + {fixed_width} fixed columns"
          ));
        }
      },
      "add" => child(1)? + child(2)?,
      "sub" => child(1)? - child(2)?,
      "mul" => child(1)? * child(2)?,
      "neg" => -child(1)?,
      other => return Err(format!("unknown graph node op {other:?}")),
    };
    nodes.push(expr);
  }
  let lookup_node = |x: &Value, ctx: &str| -> Result<Expr<Val>, String> {
    let idx = natural(x, ctx)?;
    nodes
      .get(idx)
      .cloned()
      .ok_or_else(|| format!("{ctx}: node index {idx} out of range"))
  };
  let constraints = v["zeros"]
    .as_array()
    .ok_or("circuit missing zeros array")?
    .iter()
    .map(|z| lookup_node(z, "zeros"))
    .collect::<Result<Vec<_>, _>>()?;
  let lookups = v["lookups"]
    .as_array()
    .ok_or("circuit missing lookups array")?
    .iter()
    .map(|l| {
      let arr = l.as_array().ok_or("lookup entry not array")?;
      let m = lookup_node(
        arr.first().ok_or("lookup missing multiplicity")?,
        "lookup.multiplicity",
      )?;
      let args = arr
        .get(1)
        .and_then(Value::as_array)
        .ok_or("lookup missing args array")?
        .iter()
        .map(|a| lookup_node(a, "lookup.arg"))
        .collect::<Result<Vec<_>, _>>()?;
      Ok(Lookup::push(m, args))
    })
    .collect::<Result<Vec<_>, String>>()?;
  Ok(ParsedCircuit { main_width: width, fixed_width, constraints, lookups })
}

fn parse_opt_cell(
  v: &Value,
  slots: &[V2Slot],
  ctx: &str,
) -> Result<Option<usize>, String> {
  if v.is_null() {
    return Ok(None);
  }
  let s = natural(v, ctx)?;
  let slot = slots
    .get(s)
    .ok_or_else(|| format!("{ctx}: slot index {s} out of range"))?;
  if matches!(slot, V2Slot::Invocation) {
    return Err(format!("{ctx}: physical cell references invocation slot {s}"));
  }
  Ok(Some(s))
}

fn parse_v2_wide_graph(v: &Value) -> Result<V2WideGraph, String> {
  let width = natural(&v["width"], "wide.width")?;
  let fixed_width = v
    .get("fixed_width")
    .map(|fv| natural(fv, "wide.fixed_width"))
    .transpose()?
    .unwrap_or(0);
  let total_cols = width
    .checked_add(fixed_width)
    .ok_or("wide graph total columns overflow")?;
  let raw_nodes = v["nodes"].as_array().ok_or("wide graph missing nodes")?;
  let mut nodes = Vec::with_capacity(raw_nodes.len());
  for (i, n) in raw_nodes.iter().enumerate() {
    let arr = n.as_array().ok_or_else(|| format!("wide node {i} not array"))?;
    let op = arr
      .first()
      .and_then(Value::as_str)
      .ok_or_else(|| format!("wide node {i} missing op"))?;
    let child = |k: usize| -> Result<usize, String> {
      let idx = natural(
        arr
          .get(k)
          .ok_or_else(|| format!("wide node {i} ({op}) missing operand {k}"))?,
        "wide operand",
      )?;
      if idx >= i {
        return Err(format!("wide node {i} non-topological operand {idx}"));
      }
      Ok(idx)
    };
    let node = match op {
      "const" => V2WideNode::Const(scalar(
        arr.get(1).ok_or_else(|| format!("wide const {i} missing value"))?,
        "wide const",
      )?),
      "var" => {
        let x = natural(
          arr.get(1).ok_or_else(|| format!("wide var {i} missing index"))?,
          "wide var",
        )?;
        if x >= total_cols {
          return Err(format!("wide var {x} exceeds width {total_cols}"));
        }
        V2WideNode::Var(x)
      },
      "add" => V2WideNode::Add(child(1)?, child(2)?),
      "sub" => V2WideNode::Sub(child(1)?, child(2)?),
      "mul" => V2WideNode::Mul(child(1)?, child(2)?),
      "neg" => V2WideNode::Neg(child(1)?),
      other => return Err(format!("unknown wide node op {other:?}")),
    };
    nodes.push(node);
  }
  let check_node = |x: &Value, ctx: &str| -> Result<usize, String> {
    let idx = natural(x, ctx)?;
    if idx >= nodes.len() {
      return Err(format!("{ctx}: node index {idx} out of range"));
    }
    Ok(idx)
  };
  let lookups = v["lookups"]
    .as_array()
    .ok_or("wide graph missing lookups")?
    .iter()
    .map(|l| {
      let arr = l.as_array().ok_or("wide lookup not array")?;
      let m = check_node(
        arr.first().ok_or("wide lookup missing mult")?,
        "wide lookup.mult",
      )?;
      let args = arr
        .get(1)
        .and_then(Value::as_array)
        .ok_or("wide lookup missing args")?
        .iter()
        .map(|a| check_node(a, "wide lookup.arg"))
        .collect::<Result<Vec<_>, _>>()?;
      Ok((m, args))
    })
    .collect::<Result<Vec<_>, String>>()?;
  Ok(V2WideGraph { width, fixed_width, nodes, lookups })
}

fn parse_v2_template(v: &Value, width: usize) -> Result<V2Template, String> {
  let lanes_per_row = width / 4;
  let raw_slots =
    v["slots"].as_array().ok_or("template missing slots array")?;
  let mut slots: Vec<V2Slot> = Vec::with_capacity(raw_slots.len());
  for (idx, s) in raw_slots.iter().enumerate() {
    let obj = s.as_object().ok_or_else(|| format!("slot {idx} not object"))?;
    let slot = if let Some(col_v) = obj.get("column") {
      V2Slot::Column(natural(col_v, "slot.column")?)
    } else if let Some(sum_v) = obj.get("sum") {
      let k = scalar(&sum_v["k"], "slot.sum.k")?;
      let raw_terms = sum_v["terms"]
        .as_array()
        .ok_or_else(|| format!("slot {idx} sum missing terms"))?;
      let mut terms = Vec::with_capacity(raw_terms.len());
      let check_ref =
        |s_idx: usize, cur_slots: &[V2Slot]| -> Result<(), String> {
          if s_idx >= idx {
            return Err(format!(
              "slot {idx} references non-topological slot {s_idx}"
            ));
          }
          if matches!(cur_slots[s_idx], V2Slot::Key | V2Slot::Invocation) {
            return Err(format!(
              "slot {idx} sum references key/invocation slot {s_idx}"
            ));
          }
          Ok(())
        };
      for t in raw_terms {
        let arr = t.as_array().ok_or("sum term not array")?;
        let kind =
          arr.first().and_then(Value::as_str).ok_or("sum term missing op")?;
        match kind {
          "lin" => {
            let c =
              scalar(arr.get(1).ok_or("lin missing coeff")?, "lin.coeff")?;
            let a = natural(arr.get(2).ok_or("lin missing slot")?, "lin.slot")?;
            check_ref(a, &slots)?;
            terms.push(V2Term::Lin(c, a));
          },
          "prod" => {
            let c =
              scalar(arr.get(1).ok_or("prod missing coeff")?, "prod.coeff")?;
            let a =
              natural(arr.get(2).ok_or("prod missing slot a")?, "prod.a")?;
            let b =
              natural(arr.get(3).ok_or("prod missing slot b")?, "prod.b")?;
            check_ref(a, &slots)?;
            check_ref(b, &slots)?;
            terms.push(V2Term::Prod(c, a, b));
          },
          other => return Err(format!("unknown sum term kind {other:?}")),
        }
      }
      V2Slot::Sum { k, terms }
    } else if obj.contains_key("key") {
      V2Slot::Key
    } else if obj.get("invocation").and_then(Value::as_bool) == Some(true) {
      V2Slot::Invocation
    } else {
      return Err(format!("slot {idx} has unrecognized shape: {s}"));
    };
    slots.push(slot);
  }

  let raw_rows = v["rows"].as_array().ok_or("template missing rows array")?;
  let mut rows = Vec::with_capacity(raw_rows.len());
  for (ri, r) in raw_rows.iter().enumerate() {
    let obj = r.as_object().ok_or_else(|| format!("row {ri} not object"))?;
    if let Some(g) = obj.get("gate") {
      let raw_lanes = g["lanes"]
        .as_array()
        .ok_or_else(|| format!("gate row {ri} missing lanes"))?;
      if raw_lanes.len() != lanes_per_row {
        return Err(format!(
          "gate row {ri} has {} lanes, expected {lanes_per_row}",
          raw_lanes.len()
        ));
      }
      let mut lanes = Vec::with_capacity(lanes_per_row);
      for (li, l) in raw_lanes.iter().enumerate() {
        if l.as_str() == Some("empty") {
          lanes.push(V2Lane::Empty);
        } else if let Some(gl) = l.get("gate") {
          let qm = scalar(&gl["qm"], "lane.gate.qm")?;
          let qc = scalar(&gl["qc"], "lane.gate.qc")?;
          let q_arr = gl["q"].as_array().ok_or("lane.gate missing q")?;
          if q_arr.len() != 4 {
            return Err("lane.gate q must have 4 entries".into());
          }
          let q = [
            scalar(&q_arr[0], "lane.gate.q[0]")?,
            scalar(&q_arr[1], "lane.gate.q[1]")?,
            scalar(&q_arr[2], "lane.gate.q[2]")?,
            scalar(&q_arr[3], "lane.gate.q[3]")?,
          ];
          let c_arr =
            gl["cells"].as_array().ok_or("lane.gate missing cells")?;
          if c_arr.len() != 4 {
            return Err("lane.gate cells must have 4 entries".into());
          }
          let cells = [
            parse_opt_cell(&c_arr[0], &slots, "lane.gate.cells[0]")?,
            parse_opt_cell(&c_arr[1], &slots, "lane.gate.cells[1]")?,
            parse_opt_cell(&c_arr[2], &slots, "lane.gate.cells[2]")?,
            parse_opt_cell(&c_arr[3], &slots, "lane.gate.cells[3]")?,
          ];
          lanes.push(V2Lane::Gate { qm, q, qc, cells });
        } else if let Some(ml) = l.get("msg") {
          let ts = scalar(&ml["ts"], "lane.msg.ts")?.as_canonical_u64();
          let mk = scalar(&ml["mk"], "lane.msg.mk")?;
          let mc = scalar(&ml["mc"], "lane.msg.mc")?;
          let c_arr = ml["cells"].as_array().ok_or("lane.msg missing cells")?;
          if c_arr.len() != 4 {
            return Err("lane.msg cells must have 4 entries".into());
          }
          let cells = [
            parse_opt_cell(&c_arr[0], &slots, "lane.msg.cells[0]")?,
            parse_opt_cell(&c_arr[1], &slots, "lane.msg.cells[1]")?,
            parse_opt_cell(&c_arr[2], &slots, "lane.msg.cells[2]")?,
            parse_opt_cell(&c_arr[3], &slots, "lane.msg.cells[3]")?,
          ];
          lanes.push(V2Lane::Msg { ts, mk, mc, cells });
        } else {
          return Err(format!("gate row {ri} lane {li} unrecognized: {l}"));
        }
      }
      let raw_spans = g["spans"]
        .as_array()
        .ok_or_else(|| format!("gate row {ri} missing spans"))?;
      let mut spans = Vec::with_capacity(raw_spans.len());
      for sp in raw_spans {
        let arr = sp.as_array().ok_or("span not array")?;
        if arr.len() != 2 {
          return Err("span must have 2 elements".into());
        }
        let start = natural(&arr[0], "span.start")?;
        let len = natural(&arr[1], "span.len")?;
        if start + len > lanes_per_row {
          return Err(format!(
            "span ({start}, {len}) exceeds {lanes_per_row} lanes"
          ));
        }
        spans.push((start, len));
      }
      rows.push(V2Row::Gate { lanes, spans });
    } else if let Some(m) = obj.get("message") {
      let ts = scalar(&m["ts"], "row.msg.ts")?.as_canonical_u64();
      let mk = scalar(&m["mk"], "row.msg.mk")?;
      let mc = scalar(&m["mc"], "row.msg.mc")?;
      let receive_key = m["key"].as_bool().ok_or("row.msg missing bool key")?;
      let raw_cells = m["cells"].as_array().ok_or("row.msg missing cells")?;
      if raw_cells.len() != width {
        return Err(format!(
          "message row {ri} has {} cells, expected {width}",
          raw_cells.len()
        ));
      }
      let cells = raw_cells
        .iter()
        .map(|c| parse_opt_cell(c, &slots, "row.msg.cell"))
        .collect::<Result<Vec<_>, _>>()?;
      rows.push(V2Row::Message { ts, mk, mc, receive_key, cells });
    } else {
      return Err(format!("template row {ri} unrecognized: {r}"));
    }
  }
  Ok(V2Template { slots, rows })
}

fn eval_v2_sum(k: Val, terms: &[V2Term], values: &[Val]) -> Val {
  terms.iter().fold(k, |acc, t| match *t {
    V2Term::Lin(c, s) => acc + c * values[s],
    V2Term::Prod(c, a, b) => acc + c * values[a] * values[b],
  })
}

fn v2_lane_value(lane: &V2Lane, v: &[Val]) -> Val {
  match lane {
    V2Lane::Gate { qm, q, qc, cells } => {
      let x = |i: usize| cells[i].map_or(Val::ZERO, |s| v[s]);
      *qm * x(0) * x(1)
        + q[0] * x(0)
        + q[1] * x(1)
        + q[2] * x(2)
        + q[3] * x(3)
        + *qc
    },
    V2Lane::Empty | V2Lane::Msg { .. } => Val::ZERO,
  }
}

/// Zero-copy view of a chip's wide trace rows (`matrix.width` base columns
/// borrowed directly from `trace.matrices[mi]` plus a compact mutable
/// `Vec<Val>` of per-row multiplicities at column `matrix.width`).
struct WideRowsView<'a> {
  matrix: &'a TraceMatrix<Val>,
  mults: Vec<Val>,
}

impl<'a> WideRowsView<'a> {
  fn new(
    matrix: &'a TraceMatrix<Val>,
    kind: &str,
    name: &str,
  ) -> Result<Self, String> {
    let mut mults = Vec::with_capacity(matrix.unpadded_height);
    for (r, &mult) in
      matrix.multiplicities[..matrix.unpadded_height].iter().enumerate()
    {
      if mult >= Val::ORDER_U64 {
        return Err(format!(
          "{kind} {name} row {r}: multiplicity reaches field characteristic"
        ));
      }
      mults.push(Val::from_u64(mult));
    }
    Ok(Self { matrix, mults })
  }

  #[inline]
  fn len(&self) -> usize {
    self.mults.len()
  }

  #[inline]
  fn cell(&self, row: usize, col: usize) -> Option<Val> {
    let base_w = self.matrix.width;
    if col < base_w {
      (row < self.mults.len()).then(|| self.matrix.row(row)[col])
    } else if col == base_w {
      self.mults.get(row).copied()
    } else {
      None
    }
  }

  #[inline]
  fn copy_row_into(&self, row: usize, dst: &mut [Val]) {
    let base_w = self.matrix.width;
    dst[..base_w].copy_from_slice(self.matrix.row(row));
    dst[base_w] = self.mults[row];
  }
}

fn v2_eval_slots_into(
  t: &V2Template,
  wide_rows: Option<&WideRowsView<'_>>,
  row_idxs: &[usize],
  wide_width: usize,
  out: &mut Vec<Val>,
) -> Result<(), String> {
  out.clear();
  out.resize(t.slots.len(), Val::ZERO);
  for (s, def) in t.slots.iter().enumerate() {
    out[s] = match def {
      V2Slot::Column(c) => match wide_rows {
        None => Val::ZERO,
        Some(rows) => {
          let body = *c / wide_width;
          let col = *c % wide_width;
          let &r = row_idxs.get(body).ok_or_else(|| {
            format!("slot {s} column {c} references missing body {body}")
          })?;
          rows.cell(r, col).ok_or_else(|| {
            format!("slot {s} column {c} out of range for width {wide_width}")
          })?
        },
      },
      V2Slot::Sum { k, terms } => eval_v2_sum(*k, terms, out),
      V2Slot::Key | V2Slot::Invocation => Val::ZERO,
    };
  }
  Ok(())
}

fn v2_msg_mult(mk: Val, mc: Val, mult_slot: Option<usize>, v: &[Val]) -> Val {
  mk + mult_slot.map_or(Val::ZERO, |s| mc * v[s])
}

fn v2_zero_instance_ok(
  t: &V2Template,
  wide_width: usize,
) -> Result<bool, String> {
  let mut v = Vec::with_capacity(t.slots.len());
  v2_eval_slots_into(t, None, &[], wide_width, &mut v)?;
  for row in &t.rows {
    match row {
      V2Row::Gate { lanes, spans } => {
        for &(start, len) in spans {
          let sum = lanes[start..start + len]
            .iter()
            .fold(Val::ZERO, |acc, l| acc + v2_lane_value(l, &v));
          if sum != Val::ZERO {
            return Ok(false);
          }
        }
        for lane in lanes {
          if let V2Lane::Msg { mk, mc, cells, .. } = lane
            && v2_msg_mult(*mk, *mc, cells[0], &v) != Val::ZERO
          {
            return Ok(false);
          }
        }
      },
      V2Row::Message { mk, mc, cells, .. } => {
        if v2_msg_mult(*mk, *mc, cells[0], &v) != Val::ZERO {
          return Ok(false);
        }
      },
    }
  }
  Ok(true)
}

fn extract_contiguous_payload(
  cells: &[Option<usize>],
  ctx: &str,
) -> Result<Vec<usize>, String> {
  let mut out = Vec::with_capacity(cells.len());
  let mut seen_none = false;
  for &c in cells {
    match c {
      Some(s) => {
        if seen_none {
          return Err(format!("{ctx}: non-contiguous payload cells"));
        }
        out.push(s);
      },
      None => seen_none = true,
    }
  }
  Ok(out)
}

fn eval_v2_wide_nodes(
  g: &V2WideGraph,
  wide_rows: &WideRowsView<'_>,
  row: usize,
  targets: &[usize],
  vals: &mut Vec<Val>,
) -> Vec<Val> {
  let last = targets.iter().copied().max().unwrap_or(0);
  vals.clear();
  vals.reserve(last + 1);
  for node in &g.nodes[..=last] {
    let x = match *node {
      V2WideNode::Const(k) => k,
      V2WideNode::Var(c) => {
        wide_rows.cell(row, c).expect("wide node column in bounds")
      },
      V2WideNode::Add(a, b) => vals[a] + vals[b],
      V2WideNode::Sub(a, b) => vals[a] - vals[b],
      V2WideNode::Mul(a, b) => vals[a] * vals[b],
      V2WideNode::Neg(a) => -vals[a],
    };
    vals.push(x);
  }
  targets.iter().map(|&idx| vals[idx]).collect()
}

fn eval_v2_wide_into(g: &V2WideGraph, full_row: &[Val], vals: &mut Vec<Val>) {
  vals.clear();
  vals.reserve(g.nodes.len());
  for node in &g.nodes {
    let x = match *node {
      V2WideNode::Const(k) => k,
      V2WideNode::Var(c) => full_row[c],
      V2WideNode::Add(a, b) => vals[a] + vals[b],
      V2WideNode::Sub(a, b) => vals[a] - vals[b],
      V2WideNode::Mul(a, b) => vals[a] * vals[b],
      V2WideNode::Neg(a) => -vals[a],
    };
    vals.push(x);
  }
}

fn trim_trailing_zeros(v: &mut Vec<Val>) {
  while v.last() == Some(&Val::ZERO) {
    v.pop();
  }
}

fn v2_unroll_instances(
  meta: &V2CircuitMeta,
  callable_id: usize,
  wide_rows: &WideRowsView<'_>,
) -> Result<Vec<Vec<usize>>, String> {
  let Some(stages) = meta.unroll_stages else {
    return Ok((0..wide_rows.len()).map(|r| vec![r]).collect());
  };
  let g = meta.wide_graph.as_ref().ok_or_else(|| {
    format!("unrolled circuit {} missing wide graph", meta.chip)
  })?;
  let var_of = |idx: usize| -> Option<usize> {
    match g.nodes[idx] {
      V2WideNode::Var(c) => Some(c),
      V2WideNode::Sub(z, x) if matches!(g.nodes[z], V2WideNode::Const(k) if k == Val::ZERO) => {
        match g.nodes[x] {
          V2WideNode::Var(c) => Some(c),
          _ => None,
        }
      },
      V2WideNode::Neg(x) => match g.nodes[x] {
        V2WideNode::Var(c) => Some(c),
        _ => None,
      },
      _ => None,
    }
  };
  let const_of = |idx: usize| -> Option<u64> {
    match g.nodes[idx] {
      V2WideNode::Const(k) => Some(k.as_canonical_u64()),
      _ => None,
    }
  };
  let cid_u64 = u64::try_from(callable_id)
    .map_err(|e| format!("callable id overflows u64: {e}"))?;
  let selfcalls: Vec<usize> = (1..g.lookups.len())
    .filter(|&j| {
      g.lookups[j].1.get(1).and_then(|&a| const_of(a)) == Some(cid_u64)
    })
    .collect();
  let [selfcall] = selfcalls[..] else {
    return Err(format!(
      "unrolled circuit {}: expected 1 self-call, found {}",
      meta.chip,
      selfcalls.len()
    ));
  };
  let sel_col = var_of(g.lookups[selfcall].0)
    .ok_or_else(|| format!("{}: self-call mult not a column", meta.chip))?;
  let stage_col = var_of(g.lookups[0].1[2])
    .ok_or_else(|| format!("{}: stage arg not a column", meta.chip))?;
  let recv_mult_col = var_of(g.lookups[0].0)
    .ok_or_else(|| format!("{}: receive mult not a column", meta.chip))?;
  let act_col = meta
    .wide_width
    .checked_sub(2)
    .ok_or_else(|| format!("{}: wide width < 2", meta.chip))?;

  let recv_nodes = &g.lookups[0].1[2..];
  let call_nodes = &g.lookups[selfcall].1[2..];
  let mut by_payload: FxHashMap<Vec<Val>, usize> = FxHashMap::default();
  let mut eval_scratch = Vec::new();
  for r in 0..wide_rows.len() {
    by_payload.insert(
      eval_v2_wide_nodes(g, wide_rows, r, recv_nodes, &mut eval_scratch),
      r,
    );
  }
  let mut chains = Vec::new();
  for r0 in 0..wide_rows.len() {
    if wide_rows.cell(r0, stage_col) == Some(Val::ZERO)
      && wide_rows.cell(r0, act_col) == Some(Val::ONE)
    {
      let mut chain = Vec::with_capacity(stages);
      chain.push(r0);
      for s in 0..stages {
        let r = *chain.last().expect("non-empty chain");
        let want_sel = if s + 1 < stages { Val::ONE } else { Val::ZERO };
        if wide_rows.cell(r, sel_col) != Some(want_sel)
          || wide_rows.cell(r, act_col) != Some(Val::ONE)
          || (s > 0 && wide_rows.cell(r, recv_mult_col) != Some(Val::ONE))
        {
          return Err(format!(
            "{}: unrolled stage {s} row {r} does not match expected body flags",
            meta.chip
          ));
        }
        if s + 1 < stages {
          let next_payload =
            eval_v2_wide_nodes(g, wide_rows, r, call_nodes, &mut eval_scratch);
          let &next_r = by_payload.get(&next_payload).ok_or_else(|| {
            format!(
              "{}: unrolled stage {s} self-call has no callee row",
              meta.chip
            )
          })?;
          chain.push(next_r);
        }
      }
      chains.push(chain);
    }
  }
  Ok(chains)
}

struct V2ExtractedReceive {
  chunked: bool,
  mk: Val,
  mc: Val,
  mult_slot: Option<usize>,
  payload_slots: Vec<usize>,
}

struct V2ChunkedSend {
  key_slot: usize,
  base_sub: usize,
  mk: Val,
  mc: Val,
  mult_slot: Option<usize>,
  payload_slots: Vec<usize>,
}

#[derive(Clone, Copy)]
enum V2EmitKind {
  Map,
  Rom,
}

struct V2EmitSpec {
  kind: V2EmitKind,
  ts: u64,
  mk: Val,
  mc: Val,
  mult_slot: Option<usize>,
  is_lane: bool,
  cells: Vec<Option<usize>>,
}

struct V2TemplateInfo {
  receive: V2ExtractedReceive,
  chunked_sends: Vec<V2ChunkedSend>,
  emits: Vec<V2EmitSpec>,
  call_or_rom_mults: Vec<(Val, Val, Option<usize>)>,
}

fn extract_v2_template_info(
  chip: &str,
  callable_id: usize,
  n_funcs: usize,
  t: &V2Template,
  code_to_bus: &FxHashMap<u64, (u64, u64, bool)>,
) -> Result<V2TemplateInfo, String> {
  let mut recv_chunks: Vec<(usize, Val, Val, Option<usize>, Vec<usize>)> =
    Vec::new();
  let mut unchunked_recv: Option<V2ExtractedReceive> = None;
  let mut keyed_sends: FxHashMap<
    usize,
    Vec<(usize, usize, Val, Val, Option<usize>, Vec<usize>)>,
  > = FxHashMap::default();
  let mut emits: Vec<V2EmitSpec> = Vec::new();
  let mut call_or_rom_mults: Vec<(Val, Val, Option<usize>)> = Vec::new();
  let neg_one = -Val::ONE;

  for (ri, row) in t.rows.iter().enumerate() {
    match row {
      V2Row::Gate { lanes, .. } => {
        for (li, lane) in lanes.iter().enumerate() {
          let V2Lane::Msg { ts, mk, mc, cells } = lane else { continue };
          let &(tag, sub, is_lane) = code_to_bus.get(ts).ok_or_else(|| {
            format!("{chip} row {ri} lane {li}: unknown bus code {ts}")
          })?;
          if !is_lane {
            return Err(format!(
              "{chip} row {ri} lane {li}: lane msg uses non-lane bus {ts}"
            ));
          }
          let base_sub = usize::try_from(sub % CHUNK_STRIDE)
            .map_err(|e| format!("bus sub overflows usize: {e}"))?;
          if tag == CALL_TAG
            && sub == u64::try_from(callable_id).unwrap_or(u64::MAX)
            && *mk == Val::ZERO
            && *mc == neg_one
          {
            let payload_slots =
              extract_contiguous_payload(&cells[1..], "lane receive")?;
            if unchunked_recv.is_some() {
              return Err(format!("{chip}: duplicate unchunked receive"));
            }
            unchunked_recv = Some(V2ExtractedReceive {
              chunked: false,
              mk: *mk,
              mc: *mc,
              mult_slot: cells[0],
              payload_slots,
            });
          } else if tag == CALL_TAG && base_sub < n_funcs {
            call_or_rom_mults.push((*mk, *mc, cells[0]));
          } else if tag == CALL_TAG {
            emits.push(V2EmitSpec {
              kind: V2EmitKind::Map,
              ts: *ts,
              mk: *mk,
              mc: *mc,
              mult_slot: cells[0],
              is_lane: true,
              cells: cells.to_vec(),
            });
          } else if tag == ROM_TAG {
            call_or_rom_mults.push((*mk, *mc, cells[0]));
            emits.push(V2EmitSpec {
              kind: V2EmitKind::Rom,
              ts: *ts,
              mk: *mk,
              mc: *mc,
              mult_slot: cells[0],
              is_lane: true,
              cells: cells.to_vec(),
            });
          } else {
            return Err(format!("{chip}: unsupported bus tag {tag}"));
          }
        }
      },
      V2Row::Message { ts, mk, mc, receive_key, cells } => {
        let &(tag, sub, is_lane) = code_to_bus
          .get(ts)
          .ok_or_else(|| format!("{chip} row {ri}: unknown bus code {ts}"))?;
        if is_lane {
          return Err(format!(
            "{chip} row {ri}: full-row message uses lane bus {ts}"
          ));
        }
        let base_sub = usize::try_from(sub % CHUNK_STRIDE)
          .map_err(|e| format!("bus sub overflows usize: {e}"))?;
        if *receive_key {
          if tag != CALL_TAG || base_sub != callable_id || sub < CHUNK_STRIDE {
            return Err(format!(
              "{chip} row {ri}: malformed chunked receive bus ({tag}, {sub})"
            ));
          }
          if cells[1].is_some() {
            return Err(format!(
              "{chip} row {ri}: chunked receive has non-null key cell"
            ));
          }
          let chunk_idx = usize::try_from(sub / CHUNK_STRIDE - 1)
            .map_err(|e| format!("chunk index overflows usize: {e}"))?;
          let payload_part =
            extract_contiguous_payload(&cells[2..], "chunked receive")?;
          recv_chunks.push((chunk_idx, *mk, *mc, cells[0], payload_part));
          continue;
        }
        if tag == CALL_TAG
          && sub == u64::try_from(callable_id).unwrap_or(u64::MAX)
          && *mk == Val::ZERO
          && *mc == neg_one
        {
          let payload_slots =
            extract_contiguous_payload(&cells[1..], "row receive")?;
          if unchunked_recv.is_some() {
            return Err(format!("{chip}: duplicate unchunked receive"));
          }
          unchunked_recv = Some(V2ExtractedReceive {
            chunked: false,
            mk: *mk,
            mc: *mc,
            mult_slot: cells[0],
            payload_slots,
          });
          continue;
        }
        if let Some(ks) = cells[1]
          && matches!(t.slots[ks], V2Slot::Key)
        {
          if tag != CALL_TAG || sub < CHUNK_STRIDE {
            return Err(format!(
              "{chip} row {ri}: key slot {ks} on non-chunked-call bus ({tag}, {sub})"
            ));
          }
          let chunk_idx = usize::try_from(sub / CHUNK_STRIDE - 1)
            .map_err(|e| format!("chunk index overflows usize: {e}"))?;
          let part = extract_contiguous_payload(&cells[2..], "chunked send")?;
          keyed_sends
            .entry(ks)
            .or_default()
            .push((chunk_idx, base_sub, *mk, *mc, cells[0], part));
        }
        if tag == CALL_TAG && base_sub < n_funcs {
          call_or_rom_mults.push((*mk, *mc, cells[0]));
        } else if tag == CALL_TAG {
          emits.push(V2EmitSpec {
            kind: V2EmitKind::Map,
            ts: *ts,
            mk: *mk,
            mc: *mc,
            mult_slot: cells[0],
            is_lane: false,
            cells: cells.clone(),
          });
        } else if tag == ROM_TAG {
          call_or_rom_mults.push((*mk, *mc, cells[0]));
          emits.push(V2EmitSpec {
            kind: V2EmitKind::Rom,
            ts: *ts,
            mk: *mk,
            mc: *mc,
            mult_slot: cells[0],
            is_lane: false,
            cells: cells.clone(),
          });
        } else {
          return Err(format!("{chip}: unsupported bus tag {tag}"));
        }
      },
    }
  }

  let receive = if !recv_chunks.is_empty() {
    if unchunked_recv.is_some() {
      return Err(format!("{chip}: has both chunked and unchunked receive"));
    }
    recv_chunks.sort_by_key(|x| x.0);
    let (_, mk0, mc0, ms0, _) = recv_chunks[0];
    let mut payload_slots = Vec::new();
    for (expected_idx, (c_idx, mk, mc, ms, part)) in
      recv_chunks.into_iter().enumerate()
    {
      if c_idx != expected_idx || mk != mk0 || mc != mc0 || ms != ms0 {
        return Err(format!("{chip}: inconsistent chunked receive rows"));
      }
      payload_slots.extend(part);
    }
    V2ExtractedReceive {
      chunked: true,
      mk: mk0,
      mc: mc0,
      mult_slot: ms0,
      payload_slots,
    }
  } else {
    unchunked_recv
      .ok_or_else(|| format!("{chip}: template has no receive message"))?
  };

  let mut chunked_sends = Vec::with_capacity(keyed_sends.len());
  for (key_slot, mut parts) in keyed_sends {
    parts.sort_by_key(|x| x.0);
    let (_, base_sub0, mk0, mc0, ms0, _) = parts[0];
    let mut payload_slots = Vec::new();
    for (expected_idx, (c_idx, base_sub, mk, mc, ms, part)) in
      parts.into_iter().enumerate()
    {
      if c_idx != expected_idx
        || base_sub != base_sub0
        || mk != mk0
        || mc != mc0
        || ms != ms0
      {
        return Err(format!(
          "{chip}: inconsistent chunked send rows for key slot {key_slot}"
        ));
      }
      payload_slots.extend(part);
    }
    chunked_sends.push(V2ChunkedSend {
      key_slot,
      base_sub: base_sub0,
      mk: mk0,
      mc: mc0,
      mult_slot: ms0,
      payload_slots,
    });
  }
  chunked_sends.sort_by_key(|s| s.key_slot);

  Ok(V2TemplateInfo { receive, chunked_sends, emits, call_or_rom_mults })
}

fn encode_v2_claims(
  layout: &Tiling2Layout,
  wide_claim: &[Val],
  root_key: Val,
) -> Result<Vec<Vec<Val>>, String> {
  if wide_claim.len() < 2 || wide_claim[0] != Val::from_u64(CALL_TAG) {
    return Err("wide claim does not start with [CALL, callable, ...]".into());
  }
  let w = layout.shard_width;
  let callable = wide_claim[1].as_canonical_u64();
  let payload = &wide_claim[2..];
  let rows = if payload.len() < w {
    let &(code, is_lane) = layout
      .bus_to_code
      .get(&(CALL_TAG, callable))
      .ok_or_else(|| format!("no v2 bus for entry callable {callable}"))?;
    let pad_len = if is_lane { 4 } else { w };
    let mut row = Vec::with_capacity(pad_len);
    row.push(Val::from_u64(code));
    row.extend_from_slice(payload);
    row.resize(pad_len, Val::ZERO);
    vec![row]
  } else {
    let per = w - 2;
    let mut out = Vec::new();
    for (c, chunk) in payload.chunks(per).enumerate() {
      let sub = callable
        + (u64::try_from(c).map_err(|e| format!("chunk idx overflow: {e}"))?
          + 1)
          * CHUNK_STRIDE;
      let &(code, is_lane) =
        layout.bus_to_code.get(&(CALL_TAG, sub)).ok_or_else(|| {
          format!("no v2 bus for entry callable {callable} chunk {c}")
        })?;
      if is_lane {
        return Err(format!(
          "chunked entry callable {callable} chunk {c} mapped to lane bus"
        ));
      }
      let mut row = Vec::with_capacity(w);
      row.push(Val::from_u64(code));
      row.push(root_key);
      row.extend_from_slice(chunk);
      row.resize(w, Val::ZERO);
      out.push(row);
    }
    out
  };
  if rows.len() != layout.request.len() {
    return Err(format!(
      "encoded narrow claim count ({}) disagrees with LAYOUT.json request ({})",
      rows.len(),
      layout.request.len()
    ));
  }
  let is_chunked = payload.len() >= w;
  for (c, (got, tmpl)) in rows.iter().zip(&layout.request).enumerate() {
    if got.len() != tmpl.len() || got[0] != tmpl[0] {
      return Err(format!(
        "encoded narrow claim[{c}] header/len disagrees with LAYOUT.json request"
      ));
    }
    if is_chunked && got[1] != tmpl[1] {
      return Err(format!(
        "encoded narrow claim[{c}] root key {} disagrees with LAYOUT.json request key {}",
        got[1].as_canonical_u64(),
        tmpl[1].as_canonical_u64()
      ));
    }
  }
  Ok(rows)
}

// ════════════════════════════════════════════════════════════════════════════
// Rayon-parallelized witness packing (Option C SingleCircuit + Option B Mixed)
// ════════════════════════════════════════════════════════════════════════════

const KEY_MAP_SHARDS: usize = 64;

/// Inline-first field-element key avoiding per-entry heap allocations for
/// map tuples (`N = 8`) and chunked call payloads (`N = 16`).
#[derive(Clone, Debug)]
enum InlineVals<const N: usize> {
  Inline { len: u8, data: [Val; N] },
  Heap(Box<[Val]>),
}

impl<const N: usize> InlineVals<N> {
  #[inline]
  fn from_slice(src: &[Val]) -> Self {
    if src.len() <= N
      && let Ok(len) = u8::try_from(src.len())
    {
      let mut data = [Val::ZERO; N];
      data[..src.len()].copy_from_slice(src);
      Self::Inline { len, data }
    } else {
      Self::Heap(src.into())
    }
  }

  #[inline]
  fn as_slice(&self) -> &[Val] {
    match self {
      Self::Inline { len, data } => &data[..usize::from(*len)],
      Self::Heap(b) => b,
    }
  }
}

impl<const N: usize> Borrow<[Val]> for InlineVals<N> {
  #[inline]
  fn borrow(&self) -> &[Val] {
    self.as_slice()
  }
}

impl<const N: usize> PartialEq for InlineVals<N> {
  #[inline]
  fn eq(&self, other: &Self) -> bool {
    self.as_slice() == other.as_slice()
  }
}

impl<const N: usize> Eq for InlineVals<N> {}

impl<const N: usize> Hash for InlineVals<N> {
  #[inline]
  fn hash<H: Hasher>(&self, state: &mut H) {
    self.as_slice().hash(state);
  }
}

#[inline]
fn fx_hash_vals(vals: &[Val]) -> usize {
  let mut h = FxHasher::default();
  vals.hash(&mut h);
  #[allow(clippy::cast_possible_truncation)]
  {
    h.finish() as usize
  }
}

/// 64-shard parallel hash map from chunked call payload to `(global_id, first_row)`.
struct ShardedPayloadKeyMap {
  buckets: Vec<FxHashMap<InlineVals<16>, (Val, usize)>>,
}

impl ShardedPayloadKeyMap {
  /// Build a sharded key map in parallel across `KEY_MAP_SHARDS` buckets from
  /// chunk-ordered local bucket vectors, returning `(map, duplicate_row_pairs)`
  /// where every duplicate pair `(first_row, dup_row)` matches sequential
  /// ascending-index insertion order.
  fn build_from_chunks(
    chunks: Vec<Vec<Vec<(InlineVals<16>, Val, usize, usize)>>>,
    label: &str,
  ) -> Result<(Self, Vec<(usize, usize)>), String> {
    let mut by_bucket: Vec<Vec<Vec<(InlineVals<16>, Val, usize, usize)>>> =
      (0..KEY_MAP_SHARDS).map(|_| Vec::with_capacity(chunks.len())).collect();
    for chunk in chunks {
      for (b, vec) in chunk.into_iter().enumerate() {
        if !vec.is_empty() {
          by_bucket[b].push(vec);
        }
      }
    }
    let built: Result<
      Vec<(FxHashMap<InlineVals<16>, (Val, usize)>, Vec<(usize, usize)>)>,
      String,
    > = by_bucket
      .into_par_iter()
      .map(|bucket_chunks| {
        let cap: usize = bucket_chunks.iter().map(Vec::len).sum();
        let mut map: FxHashMap<InlineVals<16>, (Val, usize)> =
          FxHashMap::with_capacity_and_hasher(cap, Default::default());
        let mut dups = Vec::new();
        for vec in bucket_chunks {
          for (key, id, row0, row_count) in vec {
            if let Some(&(_, first_row)) = map.get(key.as_slice()) {
              if row_count != 1 {
                return Err(format!(
                  "{label}: duplicate receive payload on multi-row unrolled instance ({row_count} rows)"
                ));
              }
              dups.push((first_row, row0));
            } else {
              map.insert(key, (id, row0));
            }
          }
        }
        Ok((map, dups))
      })
      .collect();
    let built = built?;
    let mut buckets = Vec::with_capacity(KEY_MAP_SHARDS);
    let mut all_dups = Vec::new();
    for (map, dups) in built {
      buckets.push(map);
      all_dups.extend(dups);
    }
    Ok((Self { buckets }, all_dups))
  }

  #[inline]
  fn get(&self, key: &[Val]) -> Option<&Val> {
    let b = fx_hash_vals(key) & (KEY_MAP_SHARDS - 1);
    self.buckets[b].get(key).map(|(id, _)| id)
  }
}

#[derive(Default)]
struct DemandMaps {
  maps: FxHashMap<InlineVals<8>, Val>,
  roms: FxHashMap<(u64, u64), Val>,
}

struct ShardPackState {
  demand: DemandMaps,
  vals: Vec<Val>,
  payload: Vec<Val>,
  tuple: Vec<Val>,
}

struct WideUnitPackState {
  demand: DemandMaps,
  full: Vec<Val>,
  vals: Vec<Val>,
  payload: Vec<Val>,
  tuple: Vec<Val>,
}

impl DemandMaps {
  fn merge(mut self, mut other: Self) -> Self {
    if self.maps.len() < other.maps.len() {
      std::mem::swap(&mut self.maps, &mut other.maps);
    }
    for (k, v) in other.maps {
      *self.maps.entry(k).or_insert(Val::ZERO) += v;
    }
    if self.roms.len() < other.roms.len() {
      std::mem::swap(&mut self.roms, &mut other.roms);
    }
    for (k, v) in other.roms {
      *self.roms.entry(k).or_insert(Val::ZERO) += v;
    }
    self
  }
}

/// Extract chunked map keys `base_sub -> (full_payload -> key)` from a compact
/// map fixed matrix slice (`rows` rows, `fixed_offset` inside stride `fixed_w`).
fn extract_chunked_map_keys(
  layout: &Tiling2Layout,
  prog: &aiur::bytecode::Program,
  n_funcs: usize,
  fixed_values: &[Val],
  fixed_w: usize,
  c_rows: usize,
  fixed_offset: usize,
  out: &mut FxHashMap<usize, FxHashMap<Vec<Val>, Val>>,
) -> Result<(), String> {
  let w = layout.shard_width;
  let mut grouped: FxHashMap<(usize, u64), Vec<(usize, Vec<Val>)>> =
    FxHashMap::default();
  for r in 0..c_rows {
    let base = r * fixed_w + fixed_offset;
    let code = fixed_values[base + 2].as_canonical_u64();
    let &(tag, sub, _lane) = layout
      .code_to_bus
      .get(&code)
      .ok_or_else(|| format!("compact map row {r} unknown bus code {code}"))?;
    if tag == CALL_TAG && sub >= CHUNK_STRIDE {
      let base_sub = usize::try_from(sub % CHUNK_STRIDE)
        .map_err(|e| format!("map sub overflow: {e}"))?;
      let chunk_idx = usize::try_from(sub / CHUNK_STRIDE - 1)
        .map_err(|e| format!("map chunk idx overflow: {e}"))?;
      let key_u64 = fixed_values[base + 3].as_canonical_u64();
      let chunk_vals = fixed_values[base + 4..base + 3 + (w - 1)].to_vec();
      grouped
        .entry((base_sub, key_u64))
        .or_default()
        .push((chunk_idx, chunk_vals));
    }
  }
  for ((base_sub, key_u64), mut parts) in grouped {
    parts.sort_by_key(|x| x.0);
    let mi = base_sub
      .checked_sub(n_funcs)
      .ok_or("chunked map base_sub precedes maps")?;
    let map_def = prog
      .maps
      .get(mi)
      .ok_or_else(|| format!("chunked map index {mi} out of range"))?;
    let in_len = prog.tables[map_def.input].rows.first().map_or(0, Vec::len);
    let out_len = prog.tables[map_def.output].rows.first().map_or(0, Vec::len);
    let plen = in_len + out_len;
    let mut payload = Vec::with_capacity(plen);
    for (_, chunk) in parts {
      payload.extend(chunk);
    }
    payload.truncate(plen);
    out.entry(base_sub).or_default().insert(payload, Val::from_u64(key_u64));
  }
  Ok(())
}

/// Pack one shard's rows for circuit `k` in parallel across instances `0..per`,
/// writing directly into disjoint row slices of `shard_buf` (stride `buf_stride`,
/// column offset `col_offset`) and returning the aggregated map/ROM demand maps.
fn pack_shard_circuit_parallel(
  layout: &Tiling2Layout,
  k: usize,
  shard_index: usize,
  n_funcs: usize,
  wide_rows: &WideRowsView<'_>,
  instances: &[Vec<usize>],
  info: &V2TemplateInfo,
  copy_pad: bool,
  rbase: usize,
  call_keys_by_callable: &FxHashMap<usize, ShardedPayloadKeyMap>,
  chunked_map_keys: &FxHashMap<usize, FxHashMap<Vec<Val>, Val>>,
  shard_buf: &mut [Val],
  buf_stride: usize,
  col_offset: usize,
) -> Result<DemandMaps, String> {
  let t = &layout.templates[k];
  let tr = t.rows.len();
  let per = layout.caps[k];
  let w = layout.shard_width;
  let wide_w = layout.circuits[k].wide_width;
  let chip_name = &layout.circuits[k].chip;

  if per == 0 || tr == 0 {
    return Ok(DemandMaps::default());
  }

  // Precompute the single copy-padding slot vector once if needed.
  let pad_vals: Option<Vec<Val>> =
    if copy_pad && shard_index * per + per > instances.len() {
      let first_inst = instances.first().ok_or_else(|| {
        format!("{chip_name}: copy padding requires at least one real instance")
      })?;
      let mut vals = Vec::with_capacity(t.slots.len());
      v2_eval_slots_into(t, Some(wide_rows), first_inst, wide_w, &mut vals)?;
      if let Some(m_slot) = info.receive.mult_slot {
        vals[m_slot] = Val::ZERO;
        for (s, def) in t.slots.iter().enumerate() {
          if let V2Slot::Sum { k: sk, terms } = def {
            vals[s] = eval_v2_sum(*sk, terms, &vals);
          }
        }
      }
      if info
        .call_or_rom_mults
        .iter()
        .any(|&(mk, mc, ms)| v2_msg_mult(mk, mc, ms, &vals) != Val::ZERO)
      {
        return Err(format!(
          "{chip_name}: copy padding would emit call/ROM sends"
        ));
      }
      Some(vals)
    } else {
      None
    };

  let mut zero_vals = Vec::with_capacity(t.slots.len());
  v2_eval_slots_into(t, None, &[], wide_w, &mut zero_vals)?;
  let inst_stride = tr
    .checked_mul(buf_stride)
    .ok_or("shard instance buffer stride overflow")?;
  let start =
    rbase.checked_mul(buf_stride).ok_or("shard row base offset overflow")?;
  let end = start
    .checked_add(per.checked_mul(inst_stride).ok_or("shard span overflow")?)
    .ok_or("shard end offset overflow")?;
  let region = &mut shard_buf[start..end];
  // When padding instances use `zero_vals` (not copy-padding) and `zero_vals`
  // writes only zeros with zero send/emit multiplicities, the pre-zeroed tail
  // slice already holds the exact padded trace and can be skipped entirely.
  let skip_zero_tail = pad_vals.is_none()
    && zero_vals.iter().all(|&v| v == Val::ZERO)
    && info
      .chunked_sends
      .iter()
      .all(|s| v2_msg_mult(s.mk, s.mc, s.mult_slot, &zero_vals) == Val::ZERO)
    && info
      .emits
      .iter()
      .all(|e| v2_msg_mult(e.mk, e.mc, e.mult_slot, &zero_vals) == Val::ZERO);
  let active_count = if skip_zero_tail {
    instances.len().saturating_sub(shard_index * per).min(per)
  } else {
    per
  };
  if active_count == 0 {
    return Ok(DemandMaps::default());
  }
  let active_region = &mut region[..active_count * inst_stride];

  active_region
    .par_chunks_exact_mut(inst_stride)
    .enumerate()
    .try_fold(
      || ShardPackState {
        demand: DemandMaps::default(),
        vals: Vec::with_capacity(t.slots.len()),
        payload: Vec::new(),
        tuple: Vec::with_capacity(w),
      },
      |mut state, (i, inst_slice)| {
        let n = shard_index * per + i;
        if n < instances.len() {
          v2_eval_slots_into(
            t,
            Some(wide_rows),
            &instances[n],
            wide_w,
            &mut state.vals,
          )?;
        } else if let Some(pv) = &pad_vals {
          state.vals.clear();
          state.vals.extend_from_slice(pv);
        } else {
          state.vals.clear();
          state.vals.extend_from_slice(&zero_vals);
        }

        for send in &info.chunked_sends {
          if v2_msg_mult(send.mk, send.mc, send.mult_slot, &state.vals)
            == Val::ZERO
          {
            state.vals[send.key_slot] = Val::ZERO;
            continue;
          }
          state.payload.clear();
          state
            .payload
            .extend(send.payload_slots.iter().map(|&s| state.vals[s]));
          state.vals[send.key_slot] = if send.base_sub < n_funcs {
            *call_keys_by_callable
              .get(&send.base_sub)
              .and_then(|m| m.get(state.payload.as_slice()))
              .ok_or_else(|| {
                format!(
                  "{chip_name}: chunked call to callable {} has no matching callee instance",
                  send.base_sub
                )
              })?
          } else {
            *chunked_map_keys
              .get(&send.base_sub)
              .and_then(|m| m.get(state.payload.as_slice()))
              .ok_or_else(|| {
                format!(
                  "{chip_name}: chunked map call to callable {} missing from compact map table",
                  send.base_sub
                )
              })?
          };
        }

        for (r, row) in t.rows.iter().enumerate() {
          let dst = &mut inst_slice[r * buf_stride + col_offset
            ..r * buf_stride + col_offset + w];
          for (j, cell_out) in dst.iter_mut().enumerate() {
            if let Some(slot) = row.cell(j) {
              *cell_out = state.vals[slot];
            }
          }
        }

        for emit in &info.emits {
          let mult = v2_msg_mult(emit.mk, emit.mc, emit.mult_slot, &state.vals);
          if mult == Val::ZERO {
            continue;
          }
          match emit.kind {
            V2EmitKind::Map => {
              let arity = if emit.is_lane { 3 } else { w - 1 };
              state.tuple.clear();
              state.tuple.push(Val::from_u64(emit.ts));
              for j in 0..arity {
                let val = emit
                  .cells
                  .get(1 + j)
                  .copied()
                  .flatten()
                  .map_or(Val::ZERO, |s| state.vals[s]);
                state.tuple.push(val);
              }
              trim_trailing_zeros(&mut state.tuple);
              if let Some(entry) =
                state.demand.maps.get_mut(state.tuple.as_slice())
              {
                *entry += mult;
              } else {
                state
                  .demand
                  .maps
                  .insert(InlineVals::<8>::from_slice(&state.tuple), mult);
              }
            },
            V2EmitKind::Rom => {
              let addr = emit
                .cells
                .get(1)
                .copied()
                .flatten()
                .map_or(Val::ZERO, |s| state.vals[s])
                .as_canonical_u64();
              *state.demand.roms.entry((emit.ts, addr)).or_insert(Val::ZERO) +=
                mult;
            },
          }
        }
        Ok::<ShardPackState, String>(state)
      },
    )
    .map(|res| res.map(|state| state.demand))
    .try_reduce(DemandMaps::default, |a, b| Ok(a.merge(b)))
}

/// Fill a compact map table's main column (`width = 1`) in parallel and return
/// the set of satisfied map keys for exact demand accounting.
fn fill_compact_map_parallel(
  w: usize,
  c_rows: usize,
  fixed_values: &[Val],
  fixed_w: usize,
  fixed_offset: usize,
  main_values: &mut [Val],
  main_stride: usize,
  main_offset: usize,
  map_demand: &FxHashMap<InlineVals<8>, Val>,
) -> FxHashSet<InlineVals<8>> {
  main_values[..c_rows * main_stride]
    .par_chunks_exact_mut(main_stride)
    .enumerate()
    .fold(
      || (FxHashSet::default(), Vec::with_capacity(w)),
      |(mut matched, mut tuple), (r, row_out)| {
        let f_base = r * fixed_w + fixed_offset;
        let sel_l = fixed_values[f_base];
        let sel_w = fixed_values[f_base + 1];
        let code = fixed_values[f_base + 2];
        let arity = if sel_l == Val::ONE {
          3
        } else if sel_w == Val::ONE {
          w - 1
        } else {
          return (matched, tuple);
        };
        tuple.clear();
        tuple.push(code);
        tuple.extend_from_slice(&fixed_values[f_base + 3..f_base + 3 + arity]);
        trim_trailing_zeros(&mut tuple);
        if let Some(&count) = map_demand.get(tuple.as_slice()) {
          row_out[main_offset] = count;
          if count != Val::ZERO {
            matched.insert(InlineVals::<8>::from_slice(&tuple));
          }
        }
        (matched, tuple)
      },
    )
    .map(|(matched, _)| matched)
    .reduce(FxHashSet::default, |mut a, mut b| {
      if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
      }
      a.extend(b);
      a
    })
}

/// Fill a compact ROM table's main columns (`width = W - 1`) in parallel and
/// return the set of satisfied `(code, addr)` keys for exact demand accounting.
fn fill_compact_rom_parallel(
  layout: &Tiling2Layout,
  c_rows: usize,
  c_main_width: usize,
  fixed_values: &[Val],
  fixed_w: usize,
  fixed_offset: usize,
  main_values: &mut [Val],
  main_stride: usize,
  main_offset: usize,
  record: &Execution<NativeField<Val>>,
  rom_demand: &FxHashMap<(u64, u64), Val>,
) -> Result<FxHashSet<(u64, u64)>, String> {
  let w = layout.shard_width;
  main_values[..c_rows * main_stride]
    .par_chunks_exact_mut(main_stride)
    .enumerate()
    .try_fold(FxHashSet::default, |mut matched, (r, row_out)| {
      let f_base = r * fixed_w + fixed_offset;
      let sel_l = fixed_values[f_base];
      let sel_w = fixed_values[f_base + 1];
      if sel_l == Val::ZERO && sel_w == Val::ZERO {
        return Ok(matched);
      }
      let code = fixed_values[f_base + 2].as_canonical_u64();
      let addr_u64 = fixed_values[f_base + 3].as_canonical_u64();
      let &(tag, sub, _lane) =
        layout.code_to_bus.get(&code).ok_or_else(|| {
          format!("compact ROM row {r}: unknown bus code {code}")
        })?;
      if tag != ROM_TAG {
        return Err(format!("compact ROM row {r}: non-ROM tag {tag}"));
      }
      let width = usize::try_from(sub % CHUNK_STRIDE)
        .map_err(|e| format!("ROM width overflow: {e}"))?;
      let chunk_idx = usize::try_from(sub / CHUNK_STRIDE)
        .map_err(|e| format!("ROM chunk idx overflow: {e}"))?;
      let addr = usize::try_from(addr_u64)
        .map_err(|e| format!("ROM addr overflow: {e}"))?;
      let count =
        rom_demand.get(&(code, addr_u64)).copied().unwrap_or(Val::ZERO);
      let dst = &mut row_out[main_offset..main_offset + c_main_width];
      dst[0] = count;
      if count != Val::ZERO {
        matched.insert((code, addr_u64));
      }
      if let Some(entry) = record.memory.get_by_width(width, addr) {
        if entry.address != addr || entry.cell.value.len() != width {
          return Err(format!(
            "ROM cell ({width}, {addr}) address/width mismatch"
          ));
        }
        if width + 2 <= w {
          if chunk_idx != 0 {
            return Err(format!(
              "unchunked ROM width {width} has nonzero chunk index {chunk_idx}"
            ));
          }
          dst[1..1 + width].copy_from_slice(entry.cell.value);
        } else {
          let per = w - 2;
          let start = chunk_idx * per;
          let end = (start + per).min(width);
          if start >= width {
            return Err(format!(
              "ROM width {width} chunk {chunk_idx} starts past width"
            ));
          }
          dst[1..1 + (end - start)]
            .copy_from_slice(&entry.cell.value[start..end]);
        }
      } else if count != Val::ZERO {
        return Err(format!(
          "compact ROM row {r} references unallocated cell ({width}, {addr})"
        ));
      }
      Ok::<FxHashSet<(u64, u64)>, String>(matched)
    })
    .try_reduce(FxHashSet::default, |mut a, b| {
      a.extend(b);
      Ok(a)
    })
}

/// Analyzed lookup descriptors of a `WideUnit` (`PeriodicMixed.lean`).
struct WideUnitLookupInfo {
  callable_id: usize,
  /// If this wide unit's receive is chunked: `(mult_node, ordered_payload_nodes)`.
  chunked_recv: Option<(usize, Vec<usize>)>,
  /// Chunked sends keyed by main column `key_col >= wide_width`:
  /// `(key_col, base_sub, mult_node, ordered_payload_nodes)`.
  chunked_sends: Vec<(usize, usize, usize, Vec<usize>)>,
  /// All map/ROM lookups emitted by this wide unit: `(is_rom, code, is_lane, mult_node, arg_nodes)`.
  emits: Vec<(bool, u64, bool, usize, Vec<usize>)>,
}

fn trim_chunked_payload_nodes(
  nodes: &mut Vec<usize>,
  g: &V2WideGraph,
  expected_len: usize,
  ctx: &str,
) -> Result<(), String> {
  if nodes.len() < expected_len {
    return Err(format!(
      "{ctx}: chunked payload has {} nodes < expected arity {expected_len}",
      nodes.len()
    ));
  }
  for (i, &node_idx) in nodes[expected_len..].iter().enumerate() {
    if !matches!(g.nodes[node_idx], V2WideNode::Const(k) if k == Val::ZERO) {
      return Err(format!(
        "{ctx}: non-zero trailing pad node at offset {}",
        expected_len + i
      ));
    }
  }
  nodes.truncate(expected_len);
  Ok(())
}

fn analyze_wide_unit_lookups(
  wu: &WideUnitSpec,
  callable_id: usize,
  n_funcs: usize,
  base_wide_width: usize,
  code_to_bus: &FxHashMap<u64, (u64, u64, bool)>,
  callable_payload_len: &impl Fn(usize) -> Result<usize, String>,
) -> Result<WideUnitLookupInfo, String> {
  let g = &wu.eval_graph;
  let id_col = g.width; // fixed column 0 is variable `mainWidth`
  let const_u64 = |idx: usize| -> Option<u64> {
    match g.nodes[idx] {
      V2WideNode::Const(k) => Some(k.as_canonical_u64()),
      _ => None,
    }
  };
  let var_col = |idx: usize| -> Option<usize> {
    match g.nodes[idx] {
      V2WideNode::Var(c) => Some(c),
      _ => None,
    }
  };

  let mut recv_chunks: Vec<(usize, usize, Vec<usize>)> = Vec::new();
  let mut keyed_sends: FxHashMap<
    usize,
    Vec<(usize, usize, usize, Vec<usize>)>,
  > = FxHashMap::default();
  let mut emits = Vec::new();

  for &(mult_node, ref args) in &g.lookups {
    let code = args.first().and_then(|&a| const_u64(a)).ok_or_else(|| {
      format!("wide unit {}: lookup arg[0] is not a constant bus code", wu.chip)
    })?;
    let &(tag, sub, is_lane) = code_to_bus.get(&code).ok_or_else(|| {
      format!("wide unit {}: unknown bus code {code}", wu.chip)
    })?;
    let base_sub = usize::try_from(sub % CHUNK_STRIDE)
      .map_err(|e| format!("bus sub overflow: {e}"))?;

    if tag == CALL_TAG && sub >= CHUNK_STRIDE {
      let chunk_idx = usize::try_from(sub / CHUNK_STRIDE - 1)
        .map_err(|e| format!("chunk idx overflow: {e}"))?;
      let key_var = args.get(1).and_then(|&a| var_col(a));
      // Keep every payload slot of the chunk verbatim (including interior
      // `Const(0)` arguments such as `Blake3::compress` calling `g_function`
      // with zeroed words) and trim only trailing chunk padding to the callee's
      // exact arity once all chunks are reassembled.
      let payload_nodes: Vec<usize> = args.iter().skip(2).copied().collect();
      if key_var == Some(id_col) && base_sub == callable_id {
        recv_chunks.push((chunk_idx, mult_node, payload_nodes));
        continue;
      }
      if let Some(kc) = key_var
        && kc >= base_wide_width
        && kc < g.width
      {
        keyed_sends.entry(kc).or_default().push((
          chunk_idx,
          base_sub,
          mult_node,
          payload_nodes,
        ));
      }
    }

    if tag == CALL_TAG && base_sub >= n_funcs {
      emits.push((false, code, is_lane, mult_node, args.clone()));
    } else if tag == ROM_TAG {
      emits.push((true, code, is_lane, mult_node, args.clone()));
    }
  }

  let chunked_recv = if !recv_chunks.is_empty() {
    recv_chunks.sort_by_key(|x| x.0);
    let mult0 = recv_chunks[0].1;
    let mut nodes = Vec::new();
    for (expected, (ci, m, part)) in recv_chunks.into_iter().enumerate() {
      if ci != expected || m != mult0 {
        return Err(format!(
          "wide unit {}: inconsistent chunked receive lookups",
          wu.chip
        ));
      }
      nodes.extend(part);
    }
    let plen = callable_payload_len(callable_id)?;
    trim_chunked_payload_nodes(
      &mut nodes,
      g,
      plen,
      &format!("wide unit {} receive", wu.chip),
    )?;
    Some((mult0, nodes))
  } else {
    None
  };

  let mut chunked_sends = Vec::with_capacity(keyed_sends.len());
  for (key_col, mut parts) in keyed_sends {
    parts.sort_by_key(|x| x.0);
    let (_, base_sub0, mult0, _) = parts[0];
    let mut nodes = Vec::new();
    for (expected, (ci, bs, m, part)) in parts.into_iter().enumerate() {
      if ci != expected || bs != base_sub0 || m != mult0 {
        return Err(format!(
          "wide unit {}: inconsistent chunked send for key col {key_col}",
          wu.chip
        ));
      }
      nodes.extend(part);
    }
    let plen = callable_payload_len(base_sub0)?;
    trim_chunked_payload_nodes(
      &mut nodes,
      g,
      plen,
      &format!(
        "wide unit {} send(key_col={key_col}, callee={base_sub0})",
        wu.chip
      ),
    )?;
    chunked_sends.push((key_col, base_sub0, mult0, nodes));
  }
  chunked_sends.sort_by_key(|x| x.0);

  Ok(WideUnitLookupInfo { callable_id, chunked_recv, chunked_sends, emits })
}

/// For each function callable `0..artifact.functions.len()`, report whether
/// its representative chip carries a recursive depth column (which appends one
/// depth word to the function's call-bus payload).
fn function_has_depth<W>(
  artifact: &TraceArtifact<W>,
) -> Result<Vec<bool>, String> {
  let chips: FxHashMap<&str, bool> = artifact
    .chips
    .iter()
    .map(|c| (c.name.as_str(), c.depth.column.is_some()))
    .collect();
  artifact
    .functions
    .iter()
    .map(|f| {
      chips.get(f.chip.as_str()).copied().ok_or_else(|| {
        format!("function {} references unknown chip {}", f.name, f.chip)
      })
    })
    .collect()
}

/// Pack all witness traces for `layout` in parallel using Rayon.
/// Returns `(traces_in_system_order, encoded_narrow_claims)`.
pub fn pack_tiling2_witness_parallel(
  layout: &Tiling2Layout,
  fixed: &Tiling2FixedMatrices,
  target_heights: &[usize],
  plan: &TracePlan<'_, NativeField<Val>>,
  record: &Execution<NativeField<Val>>,
  trace: &Trace<Val>,
  wide_claim: &[Val],
) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>), String> {
  let num_circuits = layout.circuits.len();
  let prog = plan.program().program();
  let n_funcs = prog.functions.len();

  let mut chip_index: FxHashMap<&str, usize> = FxHashMap::default();
  for (i, m) in trace.matrices.iter().enumerate() {
    chip_index.insert(m.chip.as_str(), i);
  }

  let mut circuit_callables = Vec::with_capacity(num_circuits);
  let mut callable_to_circuit: FxHashMap<usize, usize> = FxHashMap::default();
  let mut packed_chips: FxHashSet<usize> = FxHashSet::default();
  let mut wide_rows_by_circuit: Vec<WideRowsView<'_>> =
    Vec::with_capacity(num_circuits);

  for (k, meta) in layout.circuits.iter().enumerate() {
    let &mi = chip_index.get(meta.chip.as_str()).ok_or_else(|| {
      format!("tiling2 circuit {k}: unknown chip {:?} in package", meta.chip)
    })?;
    let matrix = &trace.matrices[mi];
    if matrix.width + 1 != meta.wide_width {
      return Err(format!(
        "chip {}: wide trace width + 1 ({}) != exported wide width ({})",
        meta.chip,
        matrix.width + 1,
        meta.wide_width
      ));
    }
    let cid = plan.callable_id(&meta.chip).ok_or_else(|| {
      format!("chip {} has no callable id in package", meta.chip)
    })?;
    circuit_callables.push(cid);
    callable_to_circuit.insert(cid, k);
    packed_chips.insert(mi);
    wide_rows_by_circuit.push(WideRowsView::new(matrix, "chip", &meta.chip)?);
  }

  // Register wide unit chips (Option B) so they are recognized as packed.
  let wide_unit_specs: &[WideUnitSpec] = match &layout.kind {
    Tiling2LayoutKind::MixedCompact(mc) => &mc.wide_units,
    Tiling2LayoutKind::SingleCircuit(_) => &[],
  };
  let mut wide_unit_rows: Vec<WideRowsView<'_>> =
    Vec::with_capacity(wide_unit_specs.len());
  let mut wide_unit_infos: Vec<WideUnitLookupInfo> =
    Vec::with_capacity(wide_unit_specs.len());
  let checked_prog = plan.program();
  let fn_has_depth = if wide_unit_specs.is_empty() {
    Vec::new()
  } else {
    function_has_depth(plan.artifact())?
  };
  for wu in wide_unit_specs {
    let &mi = chip_index.get(wu.chip.as_str()).ok_or_else(|| {
      format!("wide unit {:?} not found in package trace", wu.chip)
    })?;
    let matrix = &trace.matrices[mi];
    let cid = plan.callable_id(&wu.chip).ok_or_else(|| {
      format!("wide unit {} has no callable id in package", wu.chip)
    })?;
    let base_w = matrix.width + 1;
    if base_w > wu.circuit.main_width {
      return Err(format!(
        "wide unit {}: trace width + 1 ({base_w}) exceeds exported main_width ({})",
        wu.chip, wu.circuit.main_width
      ));
    }
    if matrix.unpadded_height > wu.cap {
      return Err(format!(
        "wide unit {}: execution needs {} rows, exceeding cap {}",
        wu.chip, matrix.unpadded_height, wu.cap
      ));
    }
    packed_chips.insert(mi);
    wide_unit_rows.push(WideRowsView::new(matrix, "wide unit", &wu.chip)?);
    let callable_payload_len = |sub: usize| -> Result<usize, String> {
      let in_w = checked_prog.input_width(sub).ok_or_else(|| {
        format!("wide unit {}: unknown callable id {sub} input width", wu.chip)
      })?;
      let out_w = checked_prog.output_width(sub).ok_or_else(|| {
        format!("wide unit {}: unknown callable id {sub} output width", wu.chip)
      })?;
      let has_depth = fn_has_depth.get(sub).copied().unwrap_or(false);
      Ok(in_w + out_w + usize::from(has_depth))
    };
    wide_unit_infos.push(analyze_wide_unit_lookups(
      wu,
      cid,
      n_funcs,
      base_w,
      &layout.code_to_bus,
      &callable_payload_len,
    )?);
  }

  for (i, m) in trace.matrices.iter().enumerate() {
    if m.unpadded_height > 0 && !packed_chips.contains(&i) {
      return Err(format!(
        "active chip {} ({} rows) is missing from tiling2 layout circuits",
        m.chip, m.unpadded_height
      ));
    }
  }

  let mut instances: Vec<Vec<Vec<usize>>> = Vec::with_capacity(num_circuits);
  let mut infos: Vec<V2TemplateInfo> = Vec::with_capacity(num_circuits);
  let mut copy_padding: Vec<bool> = Vec::with_capacity(num_circuits);
  let mut id_bases: Vec<u64> = Vec::with_capacity(num_circuits);
  let mut row_bases: Vec<usize> = Vec::with_capacity(num_circuits);
  let mut cur_id = 0u64;
  let mut cur_row = 0usize;

  for k in 0..num_circuits {
    let inst = v2_unroll_instances(
      &layout.circuits[k],
      circuit_callables[k],
      &wide_rows_by_circuit[k],
    )?;
    let total_cap = layout.caps[k]
      .checked_mul(layout.shards)
      .ok_or("tiling2 capacity overflow")?;
    if inst.len() > total_cap {
      return Err(format!(
        "chip {}: execution needs {} instance(s), exceeding layout capacity {} ({} x {})",
        layout.circuits[k].chip,
        inst.len(),
        total_cap,
        layout.caps[k],
        layout.shards
      ));
    }
    instances.push(inst);
    infos.push(extract_v2_template_info(
      &layout.circuits[k].chip,
      circuit_callables[k],
      n_funcs,
      &layout.templates[k],
      &layout.code_to_bus,
    )?);
    copy_padding.push(!v2_zero_instance_ok(
      &layout.templates[k],
      layout.circuits[k].wide_width,
    )?);
    id_bases.push(cur_id);
    row_bases.push(cur_row);
    cur_id = cur_id
      .checked_add(
        u64::try_from(layout.caps[k])
          .map_err(|e| format!("cap overflows u64: {e}"))?,
      )
      .ok_or("id_base overflow")?;
    cur_row = cur_row
      .checked_add(
        layout.caps[k]
          .checked_mul(layout.templates[k].rows.len())
          .ok_or("row_base overflow")?,
      )
      .ok_or("row_base overflow")?;
  }

  let global_id = |k: usize, n: usize| -> Result<Val, String> {
    let per = layout.caps[k];
    let shard =
      u64::try_from(n / per).map_err(|e| format!("shard overflow: {e}"))?;
    let local =
      u64::try_from(n % per).map_err(|e| format!("local idx overflow: {e}"))?;
    let id = shard
      .checked_mul(layout.ids_per_shard)
      .and_then(|x| x.checked_add(id_bases[k]))
      .and_then(|x| x.checked_add(local))
      .filter(|&x| x < Val::ORDER_U64)
      .ok_or("global invocation id overflow")?;
    Ok(Val::from_u64(id))
  };

  // Swap root entry instance to index 0 so its invocation id matches `request`.
  let entry_callable = usize::try_from(wide_claim[1].as_canonical_u64())
    .map_err(|e| format!("entry callable overflow: {e}"))?;
  let &entry_k = callable_to_circuit.get(&entry_callable).ok_or_else(|| {
    format!(
      "entry callable {entry_callable} not found in narrow layout circuits"
    )
  })?;
  let entry_recv = &infos[entry_k].receive;
  let mut root_pos = None;
  let mut root_vals = Vec::with_capacity(layout.templates[entry_k].slots.len());
  for (n, row_idxs) in instances[entry_k].iter().enumerate() {
    v2_eval_slots_into(
      &layout.templates[entry_k],
      Some(&wide_rows_by_circuit[entry_k]),
      row_idxs,
      layout.circuits[entry_k].wide_width,
      &mut root_vals,
    )?;
    if v2_msg_mult(
      entry_recv.mk,
      entry_recv.mc,
      entry_recv.mult_slot,
      &root_vals,
    ) != Val::ZERO
      && entry_recv.payload_slots.len() == wide_claim.len() - 2
      && entry_recv
        .payload_slots
        .iter()
        .map(|&s| root_vals[s])
        .eq(wide_claim[2..].iter().copied())
    {
      root_pos = Some(n);
      break;
    }
  }
  let root_pos = root_pos
    .ok_or("no instance of the entry chip receives the public claim")?;
  instances[entry_k].swap(0, root_pos);
  let root_key = global_id(entry_k, 0)?;
  let narrow_claims = encode_v2_claims(layout, wide_claim, root_key)?;

  // Build receive payload -> global invocation id map for every chunked callee
  // (narrow circuits + Option B wide units), parallelized across instances.
  // When physical deduplication merges multiple functions onto one chip, two
  // distinct rows can carry the exact same receive payload with nonzero
  // multiplicities; consolidate their receive multiplicities onto the first
  // instance (keeping every duplicate row `is_active = 1` with `mult = 0` so
  // all outgoing calls/ROMs remain balanced while every caller targets one
  // unique keyed receiver).
  let mut call_keys_by_callable: FxHashMap<usize, ShardedPayloadKeyMap> =
    FxHashMap::default();
  for k in 0..num_circuits {
    let recv = &infos[k].receive;
    if !recv.chunked {
      continue;
    }
    let t = &layout.templates[k];
    let wide_w = layout.circuits[k].wide_width;
    let per = layout.caps[k];
    let id_base = id_bases[k];
    let ids_per_shard = layout.ids_per_shard;
    let total = instances[k].len();
    let chunk_size =
      (total / (rayon::current_num_threads().max(1) * 4)).max(4096);
    let n_chunks = total.div_ceil(chunk_size).max(1);
    let chunks: Result<
      Vec<Vec<Vec<(InlineVals<16>, Val, usize, usize)>>>,
      String,
    > = {
      let wrows = &wide_rows_by_circuit[k];
      let insts = &instances[k];
      (0..n_chunks)
        .into_par_iter()
        .map(|ci| {
          let start = ci * chunk_size;
          let end = (start + chunk_size).min(total);
          let mut vals = Vec::with_capacity(t.slots.len());
          let mut payload = Vec::with_capacity(recv.payload_slots.len());
          let mut local_buckets: Vec<Vec<(InlineVals<16>, Val, usize, usize)>> =
            (0..KEY_MAP_SHARDS).map(|_| Vec::new()).collect();
          for (n, row_idxs) in
            insts[start..end].iter().enumerate().map(|(o, r)| (start + o, r))
          {
            v2_eval_slots_into(t, Some(wrows), row_idxs, wide_w, &mut vals)?;
            if v2_msg_mult(recv.mk, recv.mc, recv.mult_slot, &vals) != Val::ZERO
            {
              payload.clear();
              payload.extend(recv.payload_slots.iter().map(|&s| vals[s]));
              let key = InlineVals::<16>::from_slice(&payload);
              let shard = u64::try_from(n / per)
                .map_err(|e| format!("shard overflow: {e}"))?;
              let local = u64::try_from(n % per)
                .map_err(|e| format!("local idx overflow: {e}"))?;
              let id = shard
                .checked_mul(ids_per_shard)
                .and_then(|x| x.checked_add(id_base))
                .and_then(|x| x.checked_add(local))
                .filter(|&x| x < Val::ORDER_U64)
                .ok_or("global invocation id overflow")?;
              let b = fx_hash_vals(key.as_slice()) & (KEY_MAP_SHARDS - 1);
              local_buckets[b].push((
                key,
                Val::from_u64(id),
                row_idxs[0],
                row_idxs.len(),
              ));
            }
          }
          Ok(local_buckets)
        })
        .collect()
    };
    let (map, dups) = ShardedPayloadKeyMap::build_from_chunks(
      chunks?,
      &format!("chip {}", layout.circuits[k].chip),
    )?;
    let wrows_mut = &mut wide_rows_by_circuit[k];
    for (first_row, dup_row) in dups {
      let first_m = wrows_mut.mults[first_row].as_canonical_u64();
      let dup_m = wrows_mut.mults[dup_row].as_canonical_u64();
      let sum = first_m
        .checked_add(dup_m)
        .filter(|&s| s < Val::ORDER_U64)
        .ok_or_else(|| {
          format!(
            "chip {}: consolidated receive multiplicity overflows Goldilocks modulus",
            layout.circuits[k].chip
          )
        })?;
      wrows_mut.mults[first_row] = Val::from_u64(sum);
      wrows_mut.mults[dup_row] = Val::ZERO;
    }
    call_keys_by_callable.insert(circuit_callables[k], map);
  }
  for (wu, (wu_rows, wu_info)) in
    wide_unit_specs.iter().zip(wide_unit_rows.iter_mut().zip(&wide_unit_infos))
  {
    let Some((mult_node, ref payload_nodes)) = wu_info.chunked_recv else {
      continue;
    };
    let g = &wu.eval_graph;
    let full_len = g.width + g.fixed_width;
    let wu_rows_ref: &WideRowsView<'_> = wu_rows;
    let total = wu_rows_ref.len();
    let chunk_size =
      (total / (rayon::current_num_threads().max(1) * 4)).max(4096);
    let n_chunks = total.div_ceil(chunk_size).max(1);
    let chunks: Vec<Vec<Vec<(InlineVals<16>, Val, usize, usize)>>> = (0
      ..n_chunks)
      .into_par_iter()
      .map(|ci| {
        let start = ci * chunk_size;
        let end = (start + chunk_size).min(total);
        let mut full = vec![Val::ZERO; full_len];
        let mut vals = Vec::with_capacity(g.nodes.len());
        let mut payload = Vec::with_capacity(payload_nodes.len());
        let mut local_buckets: Vec<Vec<(InlineVals<16>, Val, usize, usize)>> =
          (0..KEY_MAP_SHARDS).map(|_| Vec::new()).collect();
        for r in start..end {
          wu_rows_ref.copy_row_into(r, &mut full);
          full[g.width] = Val::from_u64(wu.key_base + r as u64);
          eval_v2_wide_into(g, &full, &mut vals);
          if vals[mult_node] != Val::ZERO {
            payload.clear();
            payload.extend(payload_nodes.iter().map(|&idx| vals[idx]));
            let key = InlineVals::<16>::from_slice(&payload);
            let b = fx_hash_vals(key.as_slice()) & (KEY_MAP_SHARDS - 1);
            local_buckets[b].push((
              key,
              Val::from_u64(wu.key_base + r as u64),
              r,
              1,
            ));
          }
        }
        local_buckets
      })
      .collect();
    let (map, dups) = ShardedPayloadKeyMap::build_from_chunks(
      chunks,
      &format!("wide unit {}", wu.chip),
    )?;
    for (first_r, dup_r) in dups {
      let first_m = wu_rows.mults[first_r].as_canonical_u64();
      let dup_m = wu_rows.mults[dup_r].as_canonical_u64();
      let sum = first_m
        .checked_add(dup_m)
        .filter(|&s| s < Val::ORDER_U64)
        .ok_or_else(|| {
          format!(
            "wide unit {}: consolidated receive multiplicity overflows Goldilocks modulus",
            wu.chip
          )
        })?;
      wu_rows.mults[first_r] = Val::from_u64(sum);
      wu_rows.mults[dup_r] = Val::ZERO;
    }
    call_keys_by_callable.insert(wu_info.callable_id, map);
  }

  let has_chunked_map_send = infos
    .iter()
    .any(|info| info.chunked_sends.iter().any(|s| s.base_sub >= n_funcs))
    || wide_unit_infos
      .iter()
      .any(|wi| wi.chunked_sends.iter().any(|s| s.1 >= n_funcs));

  let mut chunked_map_keys: FxHashMap<usize, FxHashMap<Vec<Val>, Val>> =
    FxHashMap::default();

  match (&layout.kind, fixed) {
    (
      Tiling2LayoutKind::SingleCircuit(sc),
      Tiling2FixedMatrices::SingleCircuit(fixed_mat),
    ) => {
      if has_chunked_map_send {
        for c in &sc.constituents {
          if matches!(c.kind, ConstituentKind::CompactMap) {
            extract_chunked_map_keys(
              layout,
              prog,
              n_funcs,
              &fixed_mat.values,
              sc.fixed_width,
              c.rows,
              c.fixed_offset,
              &mut chunked_map_keys,
            )?;
          }
        }
      }

      let main_w = sc.main_width;
      let total_cells =
        sc.rows.checked_mul(main_w).ok_or("packed main trace size overflow")?;
      let mut packed = Val::zero_vec(total_cells);
      let mut total_demand = DemandMaps::default();

      for c in &sc.constituents {
        let ConstituentKind::Shard { shard_index } = c.kind else { continue };
        for k in 0..num_circuits {
          let d = pack_shard_circuit_parallel(
            layout,
            k,
            shard_index,
            n_funcs,
            &wide_rows_by_circuit[k],
            &instances[k],
            &infos[k],
            copy_padding[k],
            row_bases[k],
            &call_keys_by_callable,
            &chunked_map_keys,
            &mut packed,
            main_w,
            c.main_offset,
          )?;
          total_demand = total_demand.merge(d);
        }
      }

      let mut matched_maps = FxHashSet::default();
      let mut matched_roms = FxHashSet::default();
      for c in &sc.constituents {
        match c.kind {
          ConstituentKind::CompactMap => {
            matched_maps.extend(fill_compact_map_parallel(
              layout.shard_width,
              c.rows,
              &fixed_mat.values,
              sc.fixed_width,
              c.fixed_offset,
              &mut packed,
              main_w,
              c.main_offset,
              &total_demand.maps,
            ));
          },
          ConstituentKind::CompactRom => {
            matched_roms.extend(fill_compact_rom_parallel(
              layout,
              c.rows,
              c.main_width,
              &fixed_mat.values,
              sc.fixed_width,
              c.fixed_offset,
              &mut packed,
              main_w,
              c.main_offset,
              record,
              &total_demand.roms,
            )?);
          },
          ConstituentKind::Shard { .. } => {},
        }
      }

      verify_demands_matched(&total_demand, &matched_maps, &matched_roms)?;
      Ok((vec![RowMajorMatrix::new(packed, main_w)], narrow_claims))
    },

    (
      Tiling2LayoutKind::MixedCompact(mc),
      Tiling2FixedMatrices::MixedCompact { compact_fixed, .. },
    ) => {
      if has_chunked_map_send {
        for (meta, blk) in layout.compact.iter().zip(compact_fixed) {
          if meta.kind == CompactKind::Maps {
            extract_chunked_map_keys(
              layout,
              prog,
              n_funcs,
              &blk.values,
              meta.fixed_width,
              meta.rows,
              0,
              &mut chunked_map_keys,
            )?;
          }
        }
      }

      let total_circuits =
        layout.shards + mc.wide_units.len() + mc.compact_circuits.len();
      if target_heights.len() != total_circuits {
        return Err(format!(
          "mixed-compact target_heights len {} != circuit count {total_circuits}",
          target_heights.len()
        ));
      }

      let mut traces = Vec::with_capacity(total_circuits);
      let mut total_demand = DemandMaps::default();

      // 1. Narrow shards (`0..shards`)
      for (shard_index, &target_h) in
        target_heights.iter().enumerate().take(layout.shards)
      {
        let w = layout.shard_width;
        let mut buf = Val::zero_vec(
          target_h.checked_mul(w).ok_or("shard main matrix overflow")?,
        );
        for k in 0..num_circuits {
          let d = pack_shard_circuit_parallel(
            layout,
            k,
            shard_index,
            n_funcs,
            &wide_rows_by_circuit[k],
            &instances[k],
            &infos[k],
            copy_padding[k],
            row_bases[k],
            &call_keys_by_callable,
            &chunked_map_keys,
            &mut buf,
            w,
            0,
          )?;
          total_demand = total_demand.merge(d);
        }
        traces.push(RowMajorMatrix::new(buf, w));
      }

      // 2. Wide units (`shards .. shards + wide_units.len()`)
      for (wi, (wu, (wu_rows, wu_info))) in mc
        .wide_units
        .iter()
        .zip(wide_unit_rows.iter().zip(&wide_unit_infos))
        .enumerate()
      {
        let target_h = target_heights[layout.shards + wi];
        let mw = wu.circuit.main_width;
        let g = &wu.eval_graph;
        let full_len = g.width + g.fixed_width;
        let has_chunked_sends = !wu_info.chunked_sends.is_empty();
        let has_emits = !wu_info.emits.is_empty();
        let need_eval = has_chunked_sends || has_emits;
        let mut buf = Val::zero_vec(
          target_h.checked_mul(mw).ok_or("wide unit main matrix overflow")?,
        );
        let d = buf[..wu_rows.len() * mw]
          .par_chunks_exact_mut(mw)
          .enumerate()
          .try_fold(
            || WideUnitPackState {
              demand: DemandMaps::default(),
              full: if need_eval {
                vec![Val::ZERO; full_len]
              } else {
                Vec::new()
              },
              vals: if need_eval {
                Vec::with_capacity(g.nodes.len())
              } else {
                Vec::new()
              },
              payload: Vec::new(),
              tuple: Vec::new(),
            },
            |mut state, (r, row_out)| {
              wu_rows.copy_row_into(r, row_out);
              if !need_eval {
                return Ok::<WideUnitPackState, String>(state);
              }
              state.full[..mw].copy_from_slice(row_out);
              state.full[g.width] = Val::from_u64(wu.key_base + r as u64);
              eval_v2_wide_into(g, &state.full, &mut state.vals);

              if has_chunked_sends {
                for &(key_col, base_sub, mult_node, ref payload_nodes) in
                  &wu_info.chunked_sends
                {
                  if state.vals[mult_node] == Val::ZERO {
                    row_out[key_col] = Val::ZERO;
                    continue;
                  }
                  state.payload.clear();
                  state
                    .payload
                    .extend(payload_nodes.iter().map(|&idx| state.vals[idx]));
                  row_out[key_col] = if base_sub < n_funcs {
                    *call_keys_by_callable
                      .get(&base_sub)
                      .and_then(|m| m.get(state.payload.as_slice()))
                      .ok_or_else(|| {
                        format!(
                          "wide unit {}: chunked call to callable {base_sub} missing callee",
                          wu.chip
                        )
                      })?
                  } else {
                    *chunked_map_keys
                      .get(&base_sub)
                      .and_then(|m| m.get(state.payload.as_slice()))
                      .ok_or_else(|| {
                        format!(
                          "wide unit {}: chunked map call to {base_sub} missing",
                          wu.chip
                        )
                      })?
                  };
                }

                // Re-evaluate with key columns populated for emit tallying.
                if has_emits {
                  state.full[..mw].copy_from_slice(row_out);
                  eval_v2_wide_into(g, &state.full, &mut state.vals);
                }
              }

              for &(is_rom, code, _is_lane, mult_node, ref arg_nodes) in
                &wu_info.emits
              {
                let mult = state.vals[mult_node];
                if mult == Val::ZERO {
                  continue;
                }
                if is_rom {
                  let addr = arg_nodes
                    .get(1)
                    .map_or(Val::ZERO, |&idx| state.vals[idx])
                    .as_canonical_u64();
                  *state.demand.roms.entry((code, addr)).or_insert(Val::ZERO) +=
                    mult;
                } else {
                  state.tuple.clear();
                  state
                    .tuple
                    .extend(arg_nodes.iter().map(|&idx| state.vals[idx]));
                  trim_trailing_zeros(&mut state.tuple);
                  if let Some(entry) =
                    state.demand.maps.get_mut(state.tuple.as_slice())
                  {
                    *entry += mult;
                  } else {
                    state
                      .demand
                      .maps
                      .insert(InlineVals::<8>::from_slice(&state.tuple), mult);
                  }
                }
              }
              Ok::<WideUnitPackState, String>(state)
            },
          )
          .map(|res| res.map(|state| state.demand))
          .try_reduce(DemandMaps::default, |a, b| Ok(a.merge(b)))?;
        total_demand = total_demand.merge(d);
        traces.push(RowMajorMatrix::new(buf, mw));
      }

      // 3. Compact tables (`shards + wide_units.len() .. total_circuits`)
      let mut matched_maps = FxHashSet::default();
      let mut matched_roms = FxHashSet::default();
      let compact_base = layout.shards + mc.wide_units.len();
      for (ci, (meta, blk)) in
        layout.compact.iter().zip(compact_fixed).enumerate()
      {
        let target_h = target_heights[compact_base + ci];
        let mw = meta.main_width;
        let mut buf = Val::zero_vec(
          target_h.checked_mul(mw).ok_or("compact main matrix overflow")?,
        );
        match meta.kind {
          CompactKind::Maps => {
            matched_maps.extend(fill_compact_map_parallel(
              layout.shard_width,
              meta.rows,
              &blk.values,
              meta.fixed_width,
              0,
              &mut buf,
              mw,
              0,
              &total_demand.maps,
            ));
          },
          CompactKind::Roms => {
            matched_roms.extend(fill_compact_rom_parallel(
              layout,
              meta.rows,
              mw,
              &blk.values,
              meta.fixed_width,
              0,
              &mut buf,
              mw,
              0,
              record,
              &total_demand.roms,
            )?);
          },
        }
        traces.push(RowMajorMatrix::new(buf, mw));
      }

      verify_demands_matched(&total_demand, &matched_maps, &matched_roms)?;
      Ok((traces, narrow_claims))
    },

    _ => Err(
      "mismatched Tiling2Layout kind and Tiling2FixedMatrices variant".into(),
    ),
  }
}

fn verify_demands_matched(
  demand: &DemandMaps,
  matched_maps: &FxHashSet<InlineVals<8>>,
  matched_roms: &FxHashSet<(u64, u64)>,
) -> Result<(), String> {
  let unmatched_maps = demand
    .maps
    .iter()
    .filter(|(k, v)| **v != Val::ZERO && !matched_maps.contains(*k))
    .count();
  if unmatched_maps > 0 {
    return Err(format!(
      "{unmatched_maps} demanded narrow map tuple(s) missing from compact map table"
    ));
  }
  let unmatched_roms = demand
    .roms
    .iter()
    .filter(|(k, v)| **v != Val::ZERO && !matched_roms.contains(*k))
    .count();
  if unmatched_roms > 0 {
    return Err(format!(
      "{unmatched_roms} demanded narrow ROM row(s) missing from compact ROM table"
    ));
  }
  Ok(())
}

// ════════════════════════════════════════════════════════════════════════════
// `Tiling2OuterConfig`, `Tiling2OuterBackend` (CPU + CUDA + spill + cache)
// ════════════════════════════════════════════════════════════════════════════

/// Configuration for building a [`Tiling2OuterBackend`] (CPU or CUDA, transparent
/// `v6` or hiding `v6-zk`, with `lookup_group_size = 3`, optional disk spill,
/// and optional `ProverKeyCache`).
#[derive(Clone, Debug)]
pub struct Tiling2OuterConfig {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  /// LogUp lookup grouping factor (default `3`, automatically stepped down only
  /// if a circuit would exceed the blowup degree bound).
  pub lookup_group_size: usize,
  /// Optional CUDA device index (`None` selects CPU / default GPU).
  pub device: Option<i32>,
  /// Optional NVMe directory for spilling committed LDE matrices (`set_spill_dir`).
  pub spill_dir: Option<PathBuf>,
  /// Optional `ProverKeyCache` directory for persisting compiled circuits,
  /// preprocessed Merkle trees, and LDEs across invocations.
  pub prover_cache_dir: Option<PathBuf>,
  /// Retain the [`ProverKey`] for proving (`false` for verifier-only).
  pub keep_prover_key: bool,
  /// Enforce the 128-bit production FRI security floor (`true` in production).
  pub enforce_security_floor: bool,
  /// Enable stage-1 pinning for intermediate `LeanTiling2V1` recursion hops
  /// (producing a `BatchProof` verified by a downstream `StarkVerifierOuterHop`
  /// circuit; must be `false` for final `compact-v1` outer proofs).
  pub stage_1_pinning: bool,
}

impl Tiling2OuterConfig {
  pub fn new(mode: ShrinkMode, params: OuterFriParams) -> Self {
    Self {
      mode,
      params,
      lookup_group_size: DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
      device: None,
      spill_dir: None,
      prover_cache_dir: None,
      keep_prover_key: true,
      enforce_security_floor: true,
      stage_1_pinning: false,
    }
  }
}

fn expr_degree(expr: &Expr<Val>) -> usize {
  match expr {
    Expr::Const(_) | Expr::Public(_) => 0,
    Expr::Var(_) | Expr::IsFirstRow | Expr::IsLastRow | Expr::IsTransition => 1,
    Expr::Neg(a) => expr_degree(a),
    Expr::Add(a, b) | Expr::Sub(a, b) => expr_degree(a).max(expr_degree(b)),
    Expr::Mul(a, b) => expr_degree(a) + expr_degree(b),
  }
}

fn choose_lookup_group_size(
  input: &CircuitInputs<Val>,
  desired: usize,
  log_blowup: usize,
  is_zk: bool,
) -> usize {
  let max_deg =
    if is_zk { 1usize << log_blowup } else { (1usize << log_blowup) + 1 };
  let start = desired.clamp(1, MAX_LOOKUP_GROUP);
  for k in (1..=start).rev() {
    let mut lookup_deg = 1usize;
    for group in input.lookups.chunks(k) {
      let mut m_degs = Vec::with_capacity(group.len());
      let mut sum = 0usize;
      for l in group {
        let md = l.args.iter().map(expr_degree).max().unwrap_or(0);
        sum += md;
        m_degs.push(md);
      }
      lookup_deg = lookup_deg.max(sum + 1);
      for (l, &md) in group.iter().zip(&m_degs) {
        lookup_deg = lookup_deg.max(expr_degree(&l.multiplicity) + (sum - md));
      }
    }
    if lookup_deg <= max_deg {
      return k;
    }
  }
  1
}

fn pad_zero_rows_owned(
  mut mat: RowMajorMatrix<Val>,
  target_rows: usize,
) -> RowMajorMatrix<Val> {
  let w = mat.width();
  let target_len = target_rows * w;
  if mat.values.len() < target_len {
    mat.values.resize(target_len, Val::ZERO);
  }
  mat
}

fn pad_zero_rows(
  mat: &RowMajorMatrix<Val>,
  target_rows: usize,
) -> RowMajorMatrix<Val> {
  let w = mat.width();
  let mut values = mat.values.clone();
  values.resize(target_rows * w, Val::ZERO);
  RowMajorMatrix::new(values, w)
}

fn build_wide_unit_fixed(
  key_base: u64,
  target_rows: usize,
) -> RowMajorMatrix<Val> {
  let values: Vec<Val> =
    (0..target_rows).map(|r| Val::from_u64(key_base + r as u64)).collect();
  RowMajorMatrix::new(values, 1)
}

/// Gives a circuit its own copy of a shared preprocessed table, for
/// constructors that take owned inputs.
fn owned_circuit_input(shared: SharedCircuitInputs<Val>) -> CircuitInputs<Val> {
  let mut input = shared.inputs;
  if let Some(table) = shared.preprocessed {
    input.preprocessed =
      Some(Arc::try_unwrap(table).unwrap_or_else(|m| (*m).clone()));
  }
  input
}

enum Tiling2OuterSystem {
  Transparent {
    system: System<GoldilocksBlake3V6Config>,
    key: Option<ProverKey<GoldilocksBlake3V6Config>>,
    fixed: Vec<(usize, RowMajorMatrix<Val>)>,
  },
  Zk {
    system: System<GoldilocksBlake3V6ZkConfig>,
    key: Option<ProverKey<GoldilocksBlake3V6ZkConfig>>,
    fixed: Vec<(usize, RowMajorMatrix<Val>)>,
  },
}

/// Complete `LeanTiling2V1` outer STARK prover & verifier backend (Option B
/// 4-circuit mixed compact OR Option C 1-circuit `SingleCircuit`).
pub struct Tiling2OuterBackend {
  layout: Tiling2Layout,
  fixed: Tiling2FixedMatrices,
  target_heights: Vec<usize>,
  names: Vec<String>,
  config: Tiling2OuterConfig,
  system: Tiling2OuterSystem,
}

/// Enforce `Admissible.fixedActiveOk`: every circuit carrying a preprocessed
/// fixed trace must be active in a `LeanTiling2V1` outer proof (closing the
/// Option B `MixedCompact` inactive-preprocessed-circuit gap).
pub(crate) fn check_all_preprocessed_active<C: ProofConfig>(
  sys: &System<C>,
  active: &[bool],
) -> Result<(), String> {
  if active.len() != sys.circuits.len() {
    return Err(format!(
      "tiling2 active mask length {} != circuit count {}",
      active.len(),
      sys.circuits.len()
    ));
  }
  for (ci, (circuit, &is_active)) in
    sys.circuits.iter().zip(active.iter()).enumerate()
  {
    if (circuit.preprocessed_height > 0
      || sys.preprocessed_indices.get(ci).is_some_and(Option::is_some))
      && !is_active
    {
      return Err(format!(
        "tiling2 outer proof leaves preprocessed circuit {ci} inactive (Admissible.fixedActiveOk violated)"
      ));
    }
  }
  Ok(())
}

fn unpinned_ep1_preset_name(
  preset: stark_key::security::ProvedPreset,
) -> &'static str {
  use stark_key::security::ProvedPreset;
  match preset {
    ProvedPreset::Ep1Fast => "COMPACT_400KB_FAST",
    ProvedPreset::Ep1BalancedLb5 => "COMPACT_400KB_BALANCED_LB5",
    ProvedPreset::Ep1FastLb5 => "COMPACT_400KB_FAST_LB5",
    ProvedPreset::Ep1UltraZkLb5 => "ULTRA_COMPACT_400KB_ZK_LB5",
    _ => "unpinned-only EP1 preset",
  }
}

pub(crate) struct BuiltTiling2Inputs {
  pub(crate) inputs: Vec<CircuitInputs<Val>>,
  pub(crate) shard_prep_shared: Option<Arc<RowMajorMatrix<Val>>>,
  pub(crate) shard_inputs: std::ops::Range<usize>,
  pub(crate) target_heights: Vec<usize>,
  pub(crate) names: Vec<String>,
}

/// Deterministically compute the per-circuit target row heights matching
/// [`build_tiling2_circuit_inputs`] without moving or committing preprocessed
/// matrices (used so `Hop 2.5` can pack & drop wide Aiur traces BEFORE
/// `System::new_shared` allocates preprocessed LDEs/Merkle trees).
pub(crate) fn compute_tiling2_target_heights(
  layout: &Tiling2Layout,
  log_blowup: usize,
  max_log_arity: usize,
  min_log: usize,
  max_valid_log: usize,
  stage_1_pinning: bool,
  align_fri_heights: bool,
) -> Result<Vec<usize>, String> {
  let _ = log_blowup;
  let min_height = 1usize << min_log;
  let mut target_heights: Vec<usize> = Vec::new();
  match &layout.kind {
    Tiling2LayoutKind::SingleCircuit(sc) => {
      let log_h = sc.rows.ilog2() as usize;
      if log_h < min_log || log_h > max_valid_log {
        return Err(format!(
          "single_circuit height 2^{log_h} outside admissible [{min_log}, {max_valid_log}]"
        ));
      }
      target_heights.push(sc.rows);
    },
    Tiling2LayoutKind::MixedCompact(mc) => {
      let padded_log = |rows: usize| {
        rows
          .max(min_height)
          .checked_next_power_of_two()
          .map(|h| h.ilog2() as usize)
          .ok_or("tiling2 padded circuit height overflow")
      };
      let shard_raw_log = padded_log(layout.places)?;
      let wu_raw_logs: Vec<usize> = mc
        .wide_units
        .iter()
        .map(|wu| padded_log(wu.cap))
        .collect::<Result<_, _>>()?;
      let compact_raw_logs: Vec<usize> = layout
        .compact
        .iter()
        .map(|meta| padded_log(meta.rows))
        .collect::<Result<_, _>>()?;
      let max_log = shard_raw_log
        .max(wu_raw_logs.iter().copied().max().unwrap_or(min_log))
        .max(compact_raw_logs.iter().copied().max().unwrap_or(min_log));
      if max_log > max_valid_log {
        return Err(format!(
          "mixed-compact max height 2^{max_log} exceeds cap 2^{max_valid_log}"
        ));
      }
      let mla = max_log_arity.max(1);
      let align_log = |raw: usize| -> usize {
        if !align_fri_heights || mla <= 1 || raw >= max_log {
          raw
        } else {
          let rem = (max_log - raw) % mla;
          if rem == 0 { raw } else { raw + rem }
        }
      };
      let shard_h = 1usize << align_log(shard_raw_log);
      for _ in &mc.narrow_circuits {
        target_heights.push(shard_h);
      }
      for (wu, &raw_log) in mc.wide_units.iter().zip(&wu_raw_logs) {
        let wu_log = if stage_1_pinning
          && (wu.circuit.main_width > 512
            || (wu.circuit.main_width > 64 && raw_log >= 18))
        {
          raw_log
        } else {
          align_log(raw_log)
        };
        target_heights.push(1usize << wu_log);
      }
      for &raw_log in &compact_raw_logs {
        target_heights.push(1usize << align_log(raw_log));
      }
    },
  }
  Ok(target_heights)
}

pub(crate) fn build_tiling2_circuit_inputs(
  layout: &Tiling2Layout,
  fixed: &mut Tiling2FixedMatrices,
  log_blowup: usize,
  max_log_arity: usize,
  min_log: usize,
  max_valid_log: usize,
  lookup_group_size: usize,
  is_zk: bool,
  stage_1_pinning: bool,
  align_fri_heights: bool,
) -> Result<BuiltTiling2Inputs, String> {
  let min_height = 1usize << min_log;
  let mut inputs: Vec<CircuitInputs<Val>> = Vec::new();
  let mut names: Vec<String> = Vec::new();
  let mut target_heights: Vec<usize> = Vec::new();
  // The narrow shards all carry the same padded fixed table. `System::new_shared`
  // takes it as one `Arc` for all `S` shards; the prover-key cache and the
  // verifier-only path take owned inputs and get one copy per shard.
  let mut shard_prep_shared: Option<Arc<RowMajorMatrix<Val>>> = None;
  let mut shard_inputs = 0..0;

  match (&layout.kind, fixed) {
    (
      Tiling2LayoutKind::SingleCircuit(sc),
      Tiling2FixedMatrices::SingleCircuit(fmat),
    ) => {
      let log_h = sc.rows.ilog2() as usize;
      if log_h < min_log || log_h > max_valid_log {
        return Err(format!(
          "single_circuit height 2^{log_h} outside admissible [{min_log}, {max_valid_log}]"
        ));
      }
      let mut ci = CircuitInputs {
        main_width: sc.main_width,
        preprocessed: Some(fmat.clone()),
        constraints: sc.circuit.constraints.clone(),
        ext_constraints: Vec::new(),
        lookups: sc.circuit.lookups.clone(),
        lookup_group_size: 1,
      };
      ci.lookup_group_size =
        choose_lookup_group_size(&ci, lookup_group_size, log_blowup, is_zk);
      inputs.push(ci);
      names.push("tiling2_single_circuit".into());
      target_heights.push(sc.rows);
    },
    (
      Tiling2LayoutKind::MixedCompact(mc),
      Tiling2FixedMatrices::MixedCompact { shard_fixed, compact_fixed },
    ) => {
      let shard_raw_log =
        layout.places.max(min_height).next_power_of_two().ilog2() as usize;
      let wu_raw_logs: Vec<usize> = mc
        .wide_units
        .iter()
        .map(|wu| wu.cap.max(min_height).next_power_of_two().ilog2() as usize)
        .collect();
      let compact_raw_logs: Vec<usize> = layout
        .compact
        .iter()
        .map(|meta| {
          meta.rows.max(min_height).next_power_of_two().ilog2() as usize
        })
        .collect();
      let max_log = shard_raw_log
        .max(wu_raw_logs.iter().copied().max().unwrap_or(min_log))
        .max(compact_raw_logs.iter().copied().max().unwrap_or(min_log));
      if max_log > max_valid_log {
        return Err(format!(
          "mixed-compact max height 2^{max_log} exceeds cap 2^{max_valid_log}"
        ));
      }
      let mla = max_log_arity.max(1);
      let align_log = |raw: usize| -> usize {
        if !align_fri_heights || mla <= 1 || raw >= max_log {
          raw
        } else {
          let rem = (max_log - raw) % mla;
          if rem == 0 { raw } else { raw + rem }
        }
      };
      let shard_log = align_log(shard_raw_log);
      let shard_h = 1usize << shard_log;
      let owned_shard =
        std::mem::replace(shard_fixed, RowMajorMatrix::new(Vec::new(), 0));
      let mut single_shard_prep = if mc.narrow_circuits.len() == 1 {
        Some(pad_zero_rows_owned(owned_shard, shard_h))
      } else {
        shard_prep_shared =
          Some(Arc::new(pad_zero_rows_owned(owned_shard, shard_h)));
        shard_inputs = inputs.len()..inputs.len() + mc.narrow_circuits.len();
        None
      };
      for (k, nc) in mc.narrow_circuits.iter().enumerate() {
        let mut ci = CircuitInputs {
          main_width: nc.main_width,
          preprocessed: single_shard_prep.take(),
          constraints: nc.constraints.clone(),
          ext_constraints: Vec::new(),
          lookups: nc.lookups.clone(),
          lookup_group_size: 1,
        };
        ci.lookup_group_size =
          choose_lookup_group_size(&ci, lookup_group_size, log_blowup, is_zk);
        inputs.push(ci);
        names.push(format!("tiling2_shard_{k}"));
        target_heights.push(shard_h);
      }
      for (wu, &raw_log) in mc.wide_units.iter().zip(&wu_raw_logs) {
        let wu_log = if stage_1_pinning
          && (wu.circuit.main_width > 512
            || (wu.circuit.main_width > 64 && raw_log >= 18))
        {
          raw_log
        } else {
          align_log(raw_log)
        };
        let wu_h = 1usize << wu_log;
        let mut ci = CircuitInputs {
          main_width: wu.circuit.main_width,
          preprocessed: Some(build_wide_unit_fixed(wu.key_base, wu_h)),
          constraints: wu.circuit.constraints.clone(),
          ext_constraints: Vec::new(),
          lookups: wu.circuit.lookups.clone(),
          lookup_group_size: 1,
        };
        ci.lookup_group_size =
          choose_lookup_group_size(&ci, lookup_group_size, log_blowup, is_zk);
        inputs.push(ci);
        names.push(format!("tiling2_wide_{}", wu.chip));
        target_heights.push(wu_h);
      }
      for (i, (((cc, meta), blk), &raw_log)) in mc
        .compact_circuits
        .iter()
        .zip(&layout.compact)
        .zip(compact_fixed)
        .zip(&compact_raw_logs)
        .enumerate()
      {
        let clog = align_log(raw_log);
        let ch = 1usize << clog;
        let mut ci = CircuitInputs {
          main_width: cc.main_width,
          preprocessed: Some(pad_zero_rows(blk, ch)),
          constraints: cc.constraints.clone(),
          ext_constraints: Vec::new(),
          lookups: cc.lookups.clone(),
          lookup_group_size: 1,
        };
        ci.lookup_group_size =
          choose_lookup_group_size(&ci, lookup_group_size, log_blowup, is_zk);
        inputs.push(ci);
        let kind_label = match meta.kind {
          CompactKind::Maps => "maps",
          CompactKind::Roms => "roms",
        };
        names.push(format!("tiling2_compact_{kind_label}_{i}"));
        target_heights.push(ch);
      }
    },
    _ => {
      return Err(
        "mismatched Tiling2Layout kind and Tiling2FixedMatrices variant".into(),
      );
    },
  }

  Ok(BuiltTiling2Inputs {
    inputs,
    shard_prep_shared,
    shard_inputs,
    target_heights,
    names,
  })
}

pub(crate) fn release_fixed_witness_tables(fixed: &mut Tiling2FixedMatrices) {
  match fixed {
    Tiling2FixedMatrices::SingleCircuit(m) => {
      m.values = Vec::new();
      m.values.shrink_to_fit();
    },
    Tiling2FixedMatrices::MixedCompact { shard_fixed, compact_fixed } => {
      shard_fixed.values = Vec::new();
      shard_fixed.values.shrink_to_fit();
      for c in compact_fixed {
        c.values = Vec::new();
        c.values.shrink_to_fit();
      }
    },
  }
}

impl Tiling2OuterBackend {
  /// Build a [`Tiling2OuterBackend`] from a parsed [`Tiling2Layout`] and its
  /// loaded [`Tiling2FixedMatrices`].
  pub fn new(
    layout: Tiling2Layout,
    mut fixed: Tiling2FixedMatrices,
    config: Tiling2OuterConfig,
  ) -> Result<Self, String> {
    if config.enforce_security_floor {
      config.params.check_for_pinning(config.stage_1_pinning)?;
    } else if config.stage_1_pinning
      && let Some(p) = stark_key::security::match_proved_preset(
        &config.params.commitment(),
        &config.params.fri(),
      )
      && !p.supports_pinning()
    {
      return Err(format!(
        "{} (unpinned-only EP1 preset) is rejected with stage_1_pinning = true \
         (CertiFRI Preset.pinned = false); use COMPACT_400KB_BALANCED or \
         ULTRA_COMPACT_400KB_ZK",
        unpinned_ep1_preset_name(p),
      ));
    }
    if config.mode.is_zk() && config.params.log_blowup < 3 {
      return Err(format!(
        "v6-zk tiling2 backend requires log_blowup >= 3 (got {})",
        config.params.log_blowup
      ));
    }

    let is_zk = config.mode.is_zk();
    let cp = config.params.commitment();
    let fp = config.params.fri();
    let min_log = min_outer_log_height(fp, is_zk);
    let max_valid_log = if is_zk {
      multi_stark::types::v6_zk_max_log_degree(cp.log_blowup)
        .ok_or_else(|| format!("invalid v6-zk log_blowup {}", cp.log_blowup))?
    } else {
      multi_stark::types::v6_max_log_degree(cp.log_blowup, false)
    };

    let BuiltTiling2Inputs {
      inputs,
      shard_prep_shared,
      shard_inputs,
      target_heights,
      names,
    } = build_tiling2_circuit_inputs(
      &layout,
      &mut fixed,
      cp.log_blowup,
      fp.max_log_arity,
      min_log,
      max_valid_log,
      config.lookup_group_size,
      is_zk,
      config.stage_1_pinning,
      true,
    )?;

    // Only retain padded preprocessed copies when building a verifier-only
    // backend (`FullBackend::fixed_traces`). During proving (`keep_prover_key`)
    // those matrices are already owned by `ProverKey` (and spilled to disk when
    // `spill_dir` is set), so cloning them here would needlessly pin tens of
    // GiB of duplicate fixed traces in host RAM.
    let fixed_retained: Vec<(usize, RowMajorMatrix<Val>)> =
      if config.keep_prover_key {
        Vec::new()
      } else {
        inputs
          .iter()
          .enumerate()
          .filter_map(|(ci, input)| {
            let shared = shard_prep_shared
              .as_ref()
              .filter(|_| shard_inputs.contains(&ci))
              .map(|m| RowMajorMatrix::clone(m));
            shared.or_else(|| input.preprocessed.clone()).map(|m| (ci, m))
          })
          .collect()
      };
    // Witness packing for `MixedCompact` only consults `compact_fixed` (never
    // `shard_fixed`), so release `shard_fixed` immediately after `inputs` has
    // consumed it.
    if let Tiling2FixedMatrices::MixedCompact { shard_fixed, .. } = &mut fixed {
      shard_fixed.values = Vec::new();
      shard_fixed.values.shrink_to_fit();
    }
    let device = if config.keep_prover_key { config.device } else { None };
    let cache = config.prover_cache_dir.as_ref().map(ProverKeyCache::new);
    let inputs = inputs.into_iter().enumerate().map(move |(i, input)| {
      let preprocessed =
        shard_prep_shared.clone().filter(|_| shard_inputs.contains(&i));
      SharedCircuitInputs { inputs: input, preprocessed }
    });

    let system = if is_zk {
      if config.stage_1_pinning {
        return Err(
          "v6-zk tiling2 backend does not support stage_1_pinning".into(),
        );
      }
      let mut sc = GoldilocksBlake3V6ZkConfig::with_options(
        cp,
        fp,
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        device,
      );
      if let Some(dir) = &config.spill_dir {
        sc = sc.with_disk_spill(dir.clone());
      }
      #[cfg(feature = "cuda")]
      if device.is_some()
        && config.spill_dir.is_none()
        && std::env::var_os("MULTI_STARK_LDE_STORAGE").is_none()
      {
        sc = sc.with_lde_storage(multi_stark::cuda::LdeStorage::Recompute);
      }
      let (mut sys, pk) = match &cache {
        Some(c) => c.new_system(sc, inputs.map(owned_circuit_input)),
        None => System::new_shared(sc, inputs),
      };
      sys.vk_digest = compute_vk_digest_with_domain::<Val, ExtVal3>(
        &sys.circuits,
        Blake3Domain::ZkVerifyingKey,
      );
      let key = config.keep_prover_key.then_some(pk);
      #[cfg(feature = "cuda")]
      if key.is_none() {
        multi_stark::cuda::release_device_memory();
      }
      Tiling2OuterSystem::Zk { system: sys, key, fixed: fixed_retained }
    } else {
      let mut sc = GoldilocksBlake3V6Config::with_device(
        cp,
        fp,
        FriBatching::Tensor,
        device,
      );
      if config.stage_1_pinning {
        sc = sc.with_stage_1_pinning(true);
      }
      if let Some(dir) = &config.spill_dir {
        sc = sc.with_disk_spill(dir.clone());
      }
      #[cfg(feature = "cuda")]
      if device.is_some()
        && config.spill_dir.is_none()
        && std::env::var_os("MULTI_STARK_LDE_STORAGE").is_none()
      {
        sc = sc.with_lde_storage(multi_stark::cuda::LdeStorage::Recompute);
      }
      let (mut sys, pk) = match &cache {
        Some(c) => c.new_system(sc, inputs.map(owned_circuit_input)),
        None => System::new_shared(sc, inputs),
      };
      sys.vk_digest = compute_vk_digest::<Val, ExtVal3>(&sys.circuits);
      if config.stage_1_pinning {
        let budget = if config.enforce_security_floor {
          stark_key::admission::admitted_budget(&sys).map_err(|e| {
            format!("tiling2 pinned system failed admission: {e}")
          })?
        } else {
          stark_key::admission::row_budget_for_params(&sys.circuits, cp, fp)
        };
        let System {
          config: sys_cfg,
          circuits,
          preprocessed_commit,
          preprocessed_indices,
          vk_digest,
          vk_digest_64,
        } = sys;
        sys = System {
          config: sys_cfg.with_batch_row_budget(Some(budget)),
          circuits,
          preprocessed_commit,
          preprocessed_indices,
          vk_digest,
          vk_digest_64,
        };
      }
      let key = config.keep_prover_key.then_some(pk);
      #[cfg(feature = "cuda")]
      if key.is_none() {
        multi_stark::cuda::release_device_memory();
      }
      Tiling2OuterSystem::Transparent {
        system: sys,
        key,
        fixed: fixed_retained,
      }
    };

    Ok(Self { layout, fixed, target_heights, names, config, system })
  }

  pub fn layout(&self) -> &Tiling2Layout {
    &self.layout
  }

  pub fn config(&self) -> &Tiling2OuterConfig {
    &self.config
  }

  pub fn num_circuits(&self) -> usize {
    self.names.len()
  }

  pub fn circuit_names(&self) -> &[String] {
    &self.names
  }

  pub fn vk_digest(&self) -> [u8; 32] {
    match &self.system {
      Tiling2OuterSystem::Transparent { system, .. } => system.vk_digest,
      Tiling2OuterSystem::Zk { system, .. } => system.vk_digest,
    }
  }

  pub fn preprocessed_roots(&self) -> Option<Vec<[u8; 32]>> {
    match &self.system {
      Tiling2OuterSystem::Transparent { system, .. } => {
        system.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
      Tiling2OuterSystem::Zk { system, .. } => {
        system.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
    }
  }

  pub fn zk_randomizer_width(&self) -> usize {
    match &self.system {
      Tiling2OuterSystem::Transparent { .. } => 0,
      Tiling2OuterSystem::Zk { system, .. } => system.config.randomizer_width(),
    }
  }

  pub fn min_log_degree(&self) -> usize {
    self.min_log_degree_for(self.config.params)
  }

  /// Minimum ZK log degree for `params` (0 for transparent backends).
  pub fn min_log_degree_for(&self, params: OuterFriParams) -> usize {
    if !self.config.mode.is_zk() {
      return 0;
    }
    let arity_min = stark_key::security::min_zk_log_degree_for_arity(
      params.num_queries,
      3,
      params.max_log_arity,
    );
    match &self.system {
      Tiling2OuterSystem::Transparent { .. } => 0,
      Tiling2OuterSystem::Zk { system, .. } => {
        system.config.min_log_degree().max(arity_min)
      },
    }
  }

  /// Whether this unpinned outer backend's compiled `System` and preprocessed
  /// commitment are identical to one built for `(mode, params)` (which only
  /// depends on `mode`, `log_blowup`, `cap_height`, `max_log_arity`,
  /// `log_final_poly_len`, and — for ZK — `min_log_degree`, not on
  /// `num_queries` or PoW bits).
  pub fn setup_compatible_with(
    &self,
    mode: ShrinkMode,
    params: OuterFriParams,
  ) -> bool {
    if self.config.stage_1_pinning || self.config.mode != mode {
      return false;
    }
    let cur = self.config.params;
    if cur.log_blowup != params.log_blowup
      || cur.cap_height != params.cap_height
      || cur.max_log_arity != params.max_log_arity
      || cur.log_final_poly_len != params.log_final_poly_len
    {
      return false;
    }
    !mode.is_zk() || self.min_log_degree() == self.min_log_degree_for(params)
  }

  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    self.verifying_key_bytes_for(self.config.params)
  }

  /// Serialize the verifying key for `params` when its setup parameters match
  /// this backend (see [`Self::setup_compatible_with`]).
  pub fn verifying_key_bytes_for(
    &self,
    params: OuterFriParams,
  ) -> Result<Vec<u8>, String> {
    if params != self.config.params
      && !self.setup_compatible_with(self.config.mode, params)
    {
      return Err(format!(
        "tiling2 backend setup ({:?}, {:?}) is not compatible with {:?}",
        self.config.mode, self.config.params, params
      ));
    }
    let cp = params.commitment();
    let fp = params.fri();
    match &self.system {
      Tiling2OuterSystem::Transparent { system, .. } => {
        stark_key::try_to_bytes(system, cp, fp)
      },
      Tiling2OuterSystem::Zk { system, .. } => {
        stark_key::try_to_bytes_zk(system, cp, fp)
      },
    }
  }

  pub fn fixed_traces(&self) -> &[(usize, RowMajorMatrix<Val>)] {
    match &self.system {
      Tiling2OuterSystem::Transparent { fixed, .. }
      | Tiling2OuterSystem::Zk { fixed, .. } => fixed,
    }
  }

  /// Pack witness traces in parallel using Rayon without launching the STARK
  /// prover, allowing callers to drop `trace` / `record` / `plan` before GPU
  /// proving starts to minimize peak host RAM.
  pub fn pack_witness(
    &self,
    plan: &TracePlan<'_, NativeField<Val>>,
    record: &Execution<NativeField<Val>>,
    trace: &Trace<Val>,
    wide_claim: &[Val],
  ) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>), String> {
    pack_tiling2_witness_parallel(
      &self.layout,
      &self.fixed,
      &self.target_heights,
      plan,
      record,
      trace,
      wide_claim,
    )
  }

  fn release_fixed_witness_tables(&mut self) {
    release_fixed_witness_tables(&mut self.fixed);
  }

  /// Prove pre-packed witness traces (`v6` or `v6-zk`) via streaming Stage-1
  /// commitment (`prove_stage_1_streaming` + `prove_committed`), optionally
  /// dropping the prover key and fixed witness lookup tables right away to
  /// minimize peak RAM.
  pub fn prove_packed(
    &mut self,
    traces: Vec<RowMajorMatrix<Val>>,
    narrow_claims: Vec<Vec<Val>>,
    drop_key_after_prove: bool,
  ) -> Result<(Vec<Vec<Val>>, WideOuterProof, Vec<(usize, usize)>), String> {
    if drop_key_after_prove {
      self.release_fixed_witness_tables();
    }
    let dims: Vec<(usize, usize)> =
      traces.iter().map(|t| (t.height(), t.width())).collect();
    let claim_refs: Vec<&[Val]> =
      narrow_claims.iter().map(Vec::as_slice).collect();
    let proof = match &mut self.system {
      Tiling2OuterSystem::Transparent { system, key, .. } => {
        let stage1 = system.prove_stage_1_streaming(traces);
        let p = if drop_key_after_prove {
          let k = key
            .take()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          let p = system.prove_committed(&k, &claim_refs, stage1);
          drop(k);
          #[cfg(feature = "cuda")]
          multi_stark::cuda::release_device_memory();
          p
        } else {
          let k = key
            .as_ref()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          system.prove_committed(k, &claim_refs, stage1)
        };
        system
          .verify_multiple_claims(&claim_refs, &p)
          .map_err(|e| format!("tiling2 v6 self-verify failed: {e:?}"))?;
        WideOuterProof::Transparent(p)
      },
      Tiling2OuterSystem::Zk { system, key, .. } => {
        let stage1 = system.prove_stage_1_streaming(traces);
        let p = if drop_key_after_prove {
          let k = key
            .take()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          let p = system.prove_committed(&k, &claim_refs, stage1);
          drop(k);
          #[cfg(feature = "cuda")]
          multi_stark::cuda::release_device_memory();
          p
        } else {
          let k = key
            .as_ref()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          system.prove_committed(k, &claim_refs, stage1)
        };
        system
          .verify_multiple_claims(&claim_refs, &p)
          .map_err(|e| format!("tiling2 v6-zk self-verify failed: {e:?}"))?;
        WideOuterProof::Zk(p)
      },
    };
    Ok((narrow_claims, proof, dims))
  }

  /// Pack witness traces in parallel using Rayon and prove the outer `v6` or
  /// `v6-zk` STARK, returning `(narrow_claims, proof, circuit_dims)`.
  pub fn prove_execution(
    &mut self,
    plan: &TracePlan<'_, NativeField<Val>>,
    record: &Execution<NativeField<Val>>,
    trace: &Trace<Val>,
    wide_claim: &[Val],
    drop_key_after_prove: bool,
  ) -> Result<(Vec<Vec<Val>>, WideOuterProof, Vec<(usize, usize)>), String> {
    let (traces, narrow_claims) =
      self.pack_witness(plan, record, trace, wide_claim)?;
    self.prove_packed(traces, narrow_claims, drop_key_after_prove)
  }

  /// Prove pre-packed witness traces as a 1-shard Protocol `v6` `BatchProof`
  /// via streaming `prove_stage_1_streaming` (requiring
  /// `config.stage_1_pinning == true` and transparent `ShrinkMode::Stark128`),
  /// suitable as an intermediate `LeanTiling2V1` hop.
  pub fn prove_batch_packed(
    &mut self,
    traces: Vec<RowMajorMatrix<Val>>,
    narrow_claims: Vec<Vec<Val>>,
    drop_key_after_prove: bool,
  ) -> Result<
    (Vec<Vec<Val>>, BatchProof<GoldilocksBlake3V6Config>, Vec<(usize, usize)>),
    String,
  > {
    if !self.config.stage_1_pinning {
      return Err(
        "prove_batch_execution requires Tiling2OuterConfig::stage_1_pinning = true"
          .into(),
      );
    }
    if self.config.enforce_security_floor {
      self.config.params.check_pinned()?;
    } else if let Some(p) = stark_key::security::match_proved_preset(
      &self.config.params.commitment(),
      &self.config.params.fri(),
    ) && !p.supports_pinning()
    {
      return Err(format!(
        "prove_batch_packed rejects {} (unpinned-only EP1 preset) with stage_1_pinning = true; \
         use COMPACT_400KB_BALANCED or ULTRA_COMPACT_400KB_ZK",
        unpinned_ep1_preset_name(p),
      ));
    }
    if drop_key_after_prove {
      self.release_fixed_witness_tables();
    }
    let dims: Vec<(usize, usize)> =
      traces.iter().map(|t| (t.height(), t.width())).collect();
    let claim_refs: Vec<&[Val]> =
      narrow_claims.iter().map(Vec::as_slice).collect();
    let batch = match &mut self.system {
      Tiling2OuterSystem::Transparent { system, key, .. } => {
        // Always evaluate `z0` pins directly from the 1x host preprocessed and
        // main traces (and drop 1x main traces before round 2) instead of
        // calling `prove_one_shard`, which invokes `get_evaluations_on_domain`
        // on the 4x/16x preprocessed and main LDEs (materializing tens to
        // hundreds of GiB into host RAM and running redundant CPU iDFTs).
        let prove_with_key =
          |system: &System<GoldilocksBlake3V6Config>,
           k: &ProverKey<GoldilocksBlake3V6Config>,
           traces: Vec<RowMajorMatrix<Val>>|
           -> Result<BatchProof<GoldilocksBlake3V6Config>, String> {
            let arc_traces: Vec<Arc<RowMajorMatrix<Val>>> =
              traces.into_iter().map(Arc::new).collect();
            let stage1 =
              system.prove_stage_1_streaming(arc_traces.iter().map(|t| {
                TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(
                  Arc::clone(t),
                )))
              }));
            let preamble = BatchPreamble {
              headers: vec![stage1.header(&claim_refs)],
              messages: Vec::new(),
            };
            let pinning = system.pinning_transcript(&preamble);
            let point = pinning.point();
            let fixed = pinned_eval::fixed_values_from_system(
              system,
              k,
              &stage1.active,
              point,
            );
            let pin_traces = arc_traces
              .into_iter()
              .map(|arc| {
                TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(arc)))
              })
              .collect();
            let shard_pins = system.witness_pins(
              PreparedWitness { traces: pin_traces, lookups: Vec::new() },
              &fixed,
              point,
            );
            let pins = BatchPins::new(vec![shard_pins]);
            let transcript = pinning.absorb(pins.values());
            let proof = system
              .prove_batch_shard(k, stage1, &claim_refs, &transcript, &pins, 0)
              .map_err(|e| {
                format!("tiling2 intermediate prove_batch_shard failed: {e}")
              })?;
            Ok(BatchProof {
              preamble,
              proofs: vec![proof],
              pinned: pins.into_values(),
            })
          };
        let b = if drop_key_after_prove {
          let k = key
            .take()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          let b = prove_with_key(system, &k, traces)?;
          drop(k);
          #[cfg(feature = "cuda")]
          multi_stark::cuda::release_device_memory();
          b
        } else {
          let k = key
            .as_ref()
            .ok_or("verifier-only Tiling2OuterBackend cannot prove")?;
          prove_with_key(system, k, traces)?
        };
        system.verify_batch(&b).map_err(|e| {
          format!("tiling2 intermediate batch self-verify failed: {e:?}")
        })?;
        b
      },
      Tiling2OuterSystem::Zk { .. } => {
        return Err(
          "prove_batch_execution is only supported for transparent v6 intermediate hops"
            .into(),
        );
      },
    };
    Ok((narrow_claims, batch, dims))
  }

  /// Pack witness traces in parallel and prove a 1-shard Protocol `v6`
  /// `BatchProof` (requiring `config.stage_1_pinning == true` and transparent
  /// `ShrinkMode::Stark128`), suitable as an intermediate `LeanTiling2V1` hop
  /// verified by a downstream `StarkVerifierOuterHop` circuit.
  pub fn prove_batch_execution(
    &mut self,
    plan: &TracePlan<'_, NativeField<Val>>,
    record: &Execution<NativeField<Val>>,
    trace: &Trace<Val>,
    wide_claim: &[Val],
    drop_key_after_prove: bool,
  ) -> Result<
    (Vec<Vec<Val>>, BatchProof<GoldilocksBlake3V6Config>, Vec<(usize, usize)>),
    String,
  > {
    if !self.config.stage_1_pinning {
      return Err(
        "prove_batch_execution requires Tiling2OuterConfig::stage_1_pinning = true"
          .into(),
      );
    }
    if self.config.enforce_security_floor {
      self.config.params.check_pinned()?;
    } else if let Some(p) = stark_key::security::match_proved_preset(
      &self.config.params.commitment(),
      &self.config.params.fri(),
    ) && !p.supports_pinning()
    {
      return Err(format!(
        "prove_batch_execution rejects {} (unpinned-only EP1 preset) with stage_1_pinning = true; \
         use COMPACT_400KB_BALANCED or ULTRA_COMPACT_400KB_ZK",
        unpinned_ep1_preset_name(p),
      ));
    }
    let (traces, narrow_claims) =
      self.pack_witness(plan, record, trace, wide_claim)?;
    self.prove_batch_packed(traces, narrow_claims, drop_key_after_prove)
  }

  /// Encode `proof` using `compact_codec::encode_v6{,_zk}` and compute its
  /// exact [`ProofBreakdown`].
  pub fn encode_proof(
    &self,
    proof: &WideOuterProof,
  ) -> Result<(Vec<u8>, ProofBreakdown), String> {
    match (&self.system, proof) {
      (
        Tiling2OuterSystem::Transparent { system, .. },
        WideOuterProof::Transparent(p),
      ) => {
        let wire = compact_codec::encode_v6(system, p)?;
        let breakdown = breakdown::analyze_v6(p, wire.len())?;
        Ok((wire, breakdown))
      },
      (Tiling2OuterSystem::Zk { system, .. }, WideOuterProof::Zk(p)) => {
        let wire = compact_codec::encode_v6_zk(system, p)?;
        let breakdown = breakdown::analyze_v6_zk(p, wire.len())?;
        Ok((wire, breakdown))
      },
      _ => Err("tiling2 mode/proof mismatch during encode".into()),
    }
  }

  /// Decode a canonical `compact-v1` proof and return `(proof, active_count)`.
  ///
  /// Uses standard full-cap decoding (matching Lean
  /// `OuterCompact.outerAcceptsStrict`, `aiur_shrinker::decode_outer_proof`,
  /// and `Tiling2OuterBackend::prove_packed`) so honest `2^23` production EP1
  /// `LeanTiling2V1` proofs on `balanced` and `compact` are accepted by
  /// default. Call [`Self::decode_proof_qrom64`] to opt in to strict per-preset
  /// 64.0-bit QROM active trace log-degree caps.
  pub fn decode_proof(
    &self,
    bytes: &[u8],
  ) -> Result<(WideOuterProof, usize), String> {
    self.decode_proof_with(bytes, false)
  }

  /// Decode a canonical `compact-v1` proof while enforcing the exact per-preset
  /// 64.0-bit post-quantum QROM active trace log-degree cap (`balanced`:
  /// `22`/`21`, `fast`: `24`/`23`, `compact`: `19`/`18`), failing closed if the
  /// configured FRI parameters do not match a proved 64.0-bit outer preset.
  pub fn decode_proof_qrom64(
    &self,
    bytes: &[u8],
  ) -> Result<(WideOuterProof, usize), String> {
    self.decode_proof_with(bytes, true)
  }

  fn decode_proof_with(
    &self,
    bytes: &[u8],
    require_qrom64: bool,
  ) -> Result<(WideOuterProof, usize), String> {
    match &self.system {
      Tiling2OuterSystem::Transparent { system, .. } => {
        let p = if require_qrom64 {
          compact_codec::decode_v6_qrom64(system, bytes)?
        } else {
          compact_codec::decode_v6(system, bytes)?
        };
        if compact_codec::encode_v6(system, &p)? != bytes {
          return Err(
            "noncanonical compact-v1 encoding in tiling2 v6 proof".into(),
          );
        }
        let active = p.active.iter().filter(|&&a| a).count();
        Ok((WideOuterProof::Transparent(p), active))
      },
      Tiling2OuterSystem::Zk { system, .. } => {
        let p = if require_qrom64 {
          compact_codec::decode_v6_zk_qrom64(system, bytes)?
        } else {
          compact_codec::decode_v6_zk(system, bytes)?
        };
        if compact_codec::encode_v6_zk(system, &p)? != bytes {
          return Err(
            "noncanonical compact-v1 encoding in tiling2 v6-zk proof".into(),
          );
        }
        let active = p.active.iter().filter(|&&a| a).count();
        Ok((WideOuterProof::Zk(p), active))
      },
    }
  }

  /// Verify `proof` against `claims`, enforcing the proved `htensor` cap.
  pub fn verify_claims(
    &self,
    claims: &[Vec<Val>],
    proof: &WideOuterProof,
  ) -> Result<(), String> {
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let cap = stark_key::security::proved_htensor_cap_for_profile(
      self.config.params.log_blowup,
      self.config.params.num_queries,
      self.config.params.max_log_arity,
    );
    match (&self.system, proof) {
      (
        Tiling2OuterSystem::Transparent { system, .. },
        WideOuterProof::Transparent(p),
      ) => {
        check_all_preprocessed_active(system, &p.active)?;
        stark_key::security::check_shard_htensor_cap(
          system,
          &p.active,
          &p.log_degrees,
          self.config.params.log_blowup,
          cap,
        )?;
        system
          .verify_multiple_claims(&claim_refs, p)
          .map_err(|e| format!("tiling2 v6 verification failed: {e:?}"))
      },
      (Tiling2OuterSystem::Zk { system, .. }, WideOuterProof::Zk(p)) => {
        check_all_preprocessed_active(system, &p.active)?;
        stark_key::security::check_shard_htensor_cap(
          system,
          &p.active,
          &p.log_degrees,
          self.config.params.log_blowup,
          cap,
        )?;
        system
          .verify_multiple_claims(&claim_refs, p)
          .map_err(|e| format!("tiling2 v6-zk verification failed: {e:?}"))
      },
      _ => Err("tiling2 mode/proof mismatch during verify".into()),
    }
  }
}

// ════════════════════════════════════════════════════════════════════════════
// Compact pinned outer VK decoder & verifier (zero `2^23` fixed-trace rebuild!)
// ════════════════════════════════════════════════════════════════════════════

struct Seg<'a> {
  buf: &'a [u8],
  pos: usize,
}

impl<'a> Seg<'a> {
  fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    let end = self.pos.checked_add(n).ok_or("vk cursor overflow")?;
    let slice =
      self.buf.get(self.pos..end).ok_or("truncated outer verifying key")?;
    self.pos = end;
    Ok(slice)
  }

  fn u8(&mut self) -> Result<u8, String> {
    Ok(self.take(1)?[0])
  }

  fn u16(&mut self) -> Result<u16, String> {
    Ok(u16::from_le_bytes(self.take(2)?.try_into().expect("2 bytes")))
  }

  fn u32(&mut self) -> Result<u32, String> {
    Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("4 bytes")))
  }

  fn u64(&mut self) -> Result<u64, String> {
    Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("8 bytes")))
  }

  fn done(&self) -> Result<(), String> {
    if self.pos != self.buf.len() {
      return Err(format!(
        "outer verifying key has {} trailing bytes",
        self.buf.len() - self.pos
      ));
    }
    Ok(())
  }
}

fn check_outer_circuit_contexts(
  nodes: &[Node<Val>],
  zeros: &[NodeId],
  lookups: &[Lookup<NodeId>],
  lookup_prefix_len: usize,
) -> Result<(), String> {
  if lookup_prefix_len > nodes.len() {
    return Err(format!(
      "outer circuit lookup_prefix_len {lookup_prefix_len} exceeds node_count {}",
      nodes.len()
    ));
  }
  for (li, l) in lookups.iter().enumerate() {
    for id in std::iter::once(l.multiplicity).chain(l.args.iter().copied()) {
      if id.index() >= lookup_prefix_len {
        return Err(format!(
          "outer circuit lookup {li} references node {} outside lookup_prefix_len {lookup_prefix_len}",
          id.index()
        ));
      }
    }
  }
  for (id, node) in nodes[..lookup_prefix_len].iter().enumerate() {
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
        "outer circuit lookup prefix node {id} reads {what}, which a lookup may not read"
      ));
    }
  }
  let mut reached = vec![false; nodes.len()];
  for z in zeros {
    reached[z.index()] = true;
  }
  for id in (0..nodes.len()).rev() {
    if !reached[id] {
      continue;
    }
    match nodes[id] {
      Node::Var(col) if col.source == Source::Stage2 => {
        return Err(format!(
          "outer circuit constraint node {id} reads stage-2 column {}, violating Stage2-in-zeros isolation",
          col.index
        ));
      },
      Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
        reached[a.index()] = true;
        reached[b.index()] = true;
      },
      Node::Neg(a) => reached[a.index()] = true,
      _ => {},
    }
  }
  let plain_prefix_len = nodes
    .iter()
    .position(|n| match n {
      Node::Var(col) => col.source == Source::Stage2,
      Node::Public(_) => true,
      _ => false,
    })
    .unwrap_or(nodes.len());
  for z in zeros {
    if z.index() >= plain_prefix_len {
      return Err(format!(
        "outer circuit zero root {} lies outside plain prefix {plain_prefix_len} (violates constraintsPlainOk)",
        z.index()
      ));
    }
  }
  Ok(())
}

fn check_outer_numeric_admission(
  circuits: &[Circuit<Val>],
  log_blowup: usize,
  max_log_degree: usize,
  is_zk: bool,
) -> Result<(), String> {
  if circuits.is_empty() {
    return Err("outer VK must contain at least one circuit".into());
  }
  // Mirrors `OuterCompact.outerBounds` (`shards=1, claims=4, messages=0, len=64`),
  // `Preset.ultraZk.listBound = 10` for `lb = 4` (upper-bounding `balanced=8`,
  // `fast=8`, `ultra=10`) and `Preset.ultraZkLb5.listBound = 13` for `lb = 5`
  // (upper-bounding `balancedLb5=12`, `fastLb5=12`, `ultraLb5=13`), and
  // CertiFRI `Admissible.numericOk` / `Admissible.numericOkZk`.
  let outer_list_size: u128 = if log_blowup >= 5 { 13 } else { 10 };
  const OUTER_SHARDS: u128 = 1;
  const OUTER_CLAIMS: u128 = 4;
  const OUTER_MIN_LEN: u128 = 64;
  const EXT_DEGREE: u128 = 3;
  let round_budget = stark_key::admission::ROUND_BUDGET;
  let pow2 = |k: usize| -> u128 {
    u32::try_from(k)
      .ok()
      .and_then(|s| 1u128.checked_shl(s))
      .unwrap_or(u128::MAX)
  };
  let max_node_deg = |dcol: u128, dsel: u128, nodes: &[Node<Val>]| -> u128 {
    let mut buf: Vec<u128> = Vec::with_capacity(nodes.len());
    for node in nodes {
      let d = match *node {
        Node::Const(_) | Node::Public(_) => 0,
        Node::Var(_) => dcol,
        Node::IsFirstRow | Node::IsLastRow => dsel,
        Node::IsTransition => 1,
        Node::Add(a, b) | Node::Sub(a, b) => buf[a.index()].max(buf[b.index()]),
        Node::Mul(a, b) => buf[a.index()].saturating_add(buf[b.index()]),
        Node::Neg(a) => buf[a.index()],
      };
      buf.push(d);
    }
    buf.into_iter().max().unwrap_or(0)
  };

  let constraint_bound = circuits
    .iter()
    .map(|c| {
      let k = c.lookup_group_size.max(1) as u128;
      let groups = (c.graph.lookups.len() as u128).div_ceil(k).max(1);
      (c.graph.zeros.len() as u128)
        .saturating_add(groups.saturating_mul(EXT_DEGREE))
    })
    .max()
    .unwrap_or(0);
  if outer_list_size.saturating_mul(constraint_bound.saturating_sub(1))
    > round_budget
  {
    return Err(format!(
      "outer VK constraintBound {constraint_bound} exceeds ROUND_BUDGET {round_budget}"
    ));
  }

  let zeta_bound = circuits
    .iter()
    .map(|c| {
      let factors = (c.lookup_group_size.max(1) as u128) + 1;
      if is_zk {
        let zk_slices =
          2u128.saturating_mul(c.quotient_degree_for(true) as u128);
        (0..=max_log_degree)
          .map(|k| {
            let n = pow2(k);
            let dcol = pow2(k.saturating_add(1));
            let dsel = n.saturating_sub(1);
            let node = max_node_deg(dcol, dsel, &c.graph.nodes);
            let folded = factors
              .saturating_mul(node.max(dcol.max(dsel.saturating_add(dcol))));
            folded.max(n.saturating_mul(zk_slices).saturating_add(dcol))
          })
          .max()
          .unwrap_or(0)
      } else {
        let qd = c.quotient_degree() as u128;
        (0..=max_log_degree)
          .map(|k| {
            let n = pow2(k);
            let dcol = n;
            let dsel = n.saturating_sub(1);
            let node = max_node_deg(dcol, dsel, &c.graph.nodes);
            let folded = factors.saturating_mul(node.max(dcol.max(dsel)));
            folded.max(n.saturating_mul(qd).saturating_add(dcol))
          })
          .max()
          .unwrap_or(0)
      }
    })
    .max()
    .unwrap_or(0);

  let coset_bound = if is_zk {
    8u128
      .saturating_mul((circuits.len() as u128).saturating_add(1))
      .saturating_mul(pow2(
        max_log_degree.saturating_add(1).saturating_add(log_blowup),
      ))
  } else {
    8u128
      .saturating_mul(circuits.len() as u128)
      .saturating_mul(pow2(max_log_degree.saturating_add(log_blowup)))
  };
  let zeta_round =
    outer_list_size.saturating_mul(zeta_bound).saturating_add(coset_bound);
  if zeta_round > round_budget {
    return Err(format!(
      "outer VK zetaBound {zeta_bound} (round total {zeta_round}) exceeds ROUND_BUDGET {round_budget}"
    ));
  }

  let max_lookup_len = circuits
    .iter()
    .flat_map(|c| c.graph.lookups.iter().map(|l| l.args.len() as u128))
    .max()
    .unwrap_or(0);
  let len_bound = OUTER_MIN_LEN.max(max_lookup_len);
  let item_bound = circuits.iter().fold(OUTER_CLAIMS, |acc, c| {
    acc.saturating_add(
      pow2(max_log_degree).saturating_mul(c.graph.lookups.len() as u128),
    )
  });
  if outer_list_size.saturating_mul(2u128.saturating_mul(item_bound))
    > round_budget
  {
    return Err(format!(
      "outer VK itemBound {item_bound} exceeds ROUND_BUDGET {round_budget}"
    ));
  }
  if outer_list_size
    .saturating_mul(2u128.saturating_mul(item_bound).saturating_mul(len_bound))
    > round_budget
  {
    return Err(format!(
      "outer VK lookup round ({item_bound} * {len_bound}) exceeds ROUND_BUDGET {round_budget}"
    ));
  }
  let bounds_max = (circuits.len() as u128)
    .max(max_log_degree as u128)
    .max(OUTER_SHARDS)
    .max(OUTER_CLAIMS)
    .max(len_bound);
  if bounds_max >= u128::from(Val::ORDER_U64) {
    return Err(format!(
      "outer VK boundsMax {bounds_max} reaches Goldilocks order"
    ));
  }
  Ok(())
}

fn decode_circuit_from_seg(
  r: &mut Seg<'_>,
  log_blowup: usize,
  max_log_degree: usize,
  is_zk: bool,
) -> Result<Circuit<Val>, String> {
  let ext_degree = 3usize;
  let main_width = usize::from(r.u16()?);
  if main_width == 0 {
    return Err("outer circuit main_width must be nonzero".into());
  }
  let preprocessed_width = usize::from(r.u16()?);
  let preprocessed_height = usize::try_from(r.u32()?)
    .map_err(|e| format!("preprocessed_height overflow: {e}"))?;
  if preprocessed_height == 0 {
    if preprocessed_width != 0 {
      return Err(format!(
        "outer circuit has nonzero preprocessed_width {preprocessed_width} with zero preprocessed_height"
      ));
    }
  } else {
    if !preprocessed_height.is_power_of_two() {
      return Err(format!(
        "outer circuit preprocessed_height {preprocessed_height} is not a power of two"
      ));
    }
    let prep_log = preprocessed_height.ilog2() as usize;
    if prep_log > max_log_degree {
      return Err(format!(
        "outer circuit preprocessed_height 2^{prep_log} exceeds max_log_degree {max_log_degree} (log_blowup={log_blowup}, is_zk={is_zk})"
      ));
    }
  }
  let max_constraint_degree = usize::from(r.u16()?);
  let lookup_group_size = usize::from(r.u8()?);
  if !(1..=MAX_LOOKUP_GROUP).contains(&lookup_group_size) {
    return Err(format!("invalid lookup_group_size {lookup_group_size}"));
  }
  let node_count = usize::from(r.u16()?);
  let lookup_prefix_len = usize::from(r.u16()?);
  if lookup_prefix_len > node_count {
    return Err(format!(
      "outer circuit lookup_prefix_len {lookup_prefix_len} exceeds node_count {node_count}"
    ));
  }
  let mut nodes = Vec::with_capacity(node_count);
  let mut degrees: Vec<u32> = Vec::with_capacity(node_count);

  let read_id = |r: &mut Seg<'_>, limit: usize| -> Result<NodeId, String> {
    let raw = r.u16()?;
    if usize::from(raw) >= limit {
      return Err(format!("node id {raw} out of bounds ({limit})"));
    }
    Ok(NodeId(u32::from(raw)))
  };

  for i in 0..node_count {
    let tag = r.u8()?;
    let (node, deg) = match tag {
      0 => {
        let v = u64::from(r.u16()?);
        (Node::Const(Val::from_u64(v)), 0u32)
      },
      1 => {
        let v = r.u64()?;
        if u16::try_from(v).is_ok() || v >= Val::ORDER_U64 {
          return Err(format!("noncanonical ConstBig {v}"));
        }
        (Node::Const(Val::from_u64(v)), 0u32)
      },
      2 => (Node::Public(u32::from(r.u8()?)), 0u32),
      3 => (Node::IsFirstRow, 1u32),
      4 => (Node::IsLastRow, 1u32),
      5 => (Node::IsTransition, 0u32),
      6 => {
        let a = read_id(r, i)?;
        let b = read_id(r, i)?;
        let d = degrees[a.0 as usize].max(degrees[b.0 as usize]);
        (Node::Add(a, b), d)
      },
      7 => {
        let a = read_id(r, i)?;
        let b = read_id(r, i)?;
        let d = degrees[a.0 as usize].max(degrees[b.0 as usize]);
        (Node::Sub(a, b), d)
      },
      8 => {
        let a = read_id(r, i)?;
        let b = read_id(r, i)?;
        let d = degrees[a.0 as usize]
          .checked_add(degrees[b.0 as usize])
          .ok_or("node degree overflow")?;
        (Node::Mul(a, b), d)
      },
      9 => {
        let a = read_id(r, i)?;
        let d = degrees[a.0 as usize];
        (Node::Neg(a), d)
      },
      10..=15 => {
        let encoded = tag - 10;
        let source = match encoded / 2 {
          0 => Source::Preprocessed,
          1 => Source::Main,
          2 => Source::Stage2,
          _ => unreachable!(),
        };
        let offset =
          if encoded % 2 == 0 { RowOffset::Current } else { RowOffset::Next };
        let col = u32::from(r.u16()?);
        (Node::Var(ColRef { source, index: col, offset }), 1u32)
      },
      other => return Err(format!("unknown circuit node tag {other}")),
    };
    nodes.push(node);
    degrees.push(deg);
  }

  let zero_count = usize::from(r.u16()?);
  let mut zeros = Vec::with_capacity(zero_count);
  let mut user_max_degree = 0u32;
  for _ in 0..zero_count {
    let z = read_id(r, node_count)?;
    user_max_degree = user_max_degree.max(degrees[z.0 as usize]);
    zeros.push(z);
  }

  let num_lookups = usize::from(r.u16()?);
  let mut lookups = Vec::with_capacity(num_lookups);
  for _ in 0..num_lookups {
    let mult = read_id(r, node_count)?;
    let argc = usize::from(r.u16()?);
    let mut args = Vec::with_capacity(argc);
    for _ in 0..argc {
      args.push(read_id(r, node_count)?);
    }
    lookups.push(Lookup { multiplicity: mult, args });
  }

  check_outer_circuit_contexts(&nodes, &zeros, &lookups, lookup_prefix_len)?;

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
      sum =
        sum.checked_add(md).ok_or("outer circuit lookup degree overflow")?;
      m_degs.push(md);
    }
    let product_term =
      sum.checked_add(1).ok_or("outer circuit lookup degree overflow")?;
    lookup_degree = lookup_degree.max(product_term);
    for (l, &md) in group.iter().zip(&m_degs) {
      let mult_term = u64::from(degrees[l.multiplicity.0 as usize])
        .checked_add(sum - md)
        .ok_or("outer circuit lookup degree overflow")?;
      lookup_degree = lookup_degree.max(mult_term);
    }
  }
  let expected_max_degree = u64::from(user_max_degree).max(lookup_degree);
  if expected_max_degree != max_constraint_degree as u64 {
    return Err(format!(
      "outer circuit max_constraint_degree {max_constraint_degree} does not match derived {expected_max_degree}"
    ));
  }

  let s2w = stage2_width(num_lookups, lookup_group_size, ext_degree);
  let npub = num_publics(ext_degree);
  let ccount = zero_count
    + logup_constraint_count(num_lookups, lookup_group_size, ext_degree);
  let circuit = Circuit {
    graph: ConstraintGraph {
      nodes,
      degrees,
      zeros,
      lookups,
      lookup_prefix_len,
      max_constraint_degree: user_max_degree,
    },
    main_width,
    preprocessed: None,
    preprocessed_width,
    preprocessed_height,
    num_lookups,
    stage_2_width: s2w,
    num_publics: npub,
    lookup_group_size,
    constraint_count: ccount,
    max_constraint_degree,
  };
  circuit
    .check_well_formed(ext_degree)
    .map_err(|e| format!("decoded outer circuit ill-formed: {e}"))?;

  let max_quotient_degree = 1u128 << log_blowup;
  let required_quotient_degree = circuit.quotient_degree_for(is_zk);
  if (required_quotient_degree as u128) > max_quotient_degree {
    return Err(format!(
      "outer circuit max_constraint_degree {} requires quotient_degree {required_quotient_degree} > 2^{log_blowup}",
      circuit.max_constraint_degree()
    ));
  }
  if let Err(k) = circuit.graph.quotient_fits(
    circuit.quotient_degree(),
    circuit.lookup_group_size,
    Val::TWO_ADICITY,
  ) {
    return Err(format!(
      "outer circuit quotient does not fit {} chunks at trace height 2^{k} (check_quotient_fits failed)",
      circuit.quotient_degree()
    ));
  }
  Ok(circuit)
}

fn decode_trailer(
  r: &mut Seg<'_>,
  circuits: &[Circuit<Val>],
  log_blowup: usize,
  cap_height: usize,
) -> Result<(Option<Commitment>, Vec<Option<usize>>), String> {
  let preprocessed_commit = match r.u8()? {
    0 => None,
    1 => {
      let n = usize::from(r.u16()?);
      if !n.is_power_of_two() {
        return Err(format!("preprocessed commitment root count {n} not pow2"));
      }
      let mut caps = Vec::with_capacity(n);
      for _ in 0..n {
        let d: [u8; 32] = r.take(32)?.try_into().expect("32 bytes");
        caps.push(d);
      }
      Some(Commitment::from(caps))
    },
    t => return Err(format!("bad preprocessed_commit option tag {t}")),
  };
  let mut preprocessed_indices = Vec::with_capacity(circuits.len());
  let mut ranked = 0usize;
  for (ci, circuit) in circuits.iter().enumerate() {
    let v = r.u16()?;
    let has_prep = circuit.preprocessed_height > 0;
    if v == NO_PREP_INDEX {
      if has_prep {
        return Err(format!("circuit {ci} missing preprocessed index"));
      }
      preprocessed_indices.push(None);
    } else {
      if !has_prep || usize::from(v) != ranked {
        return Err(format!("circuit {ci} bad preprocessed index {v}"));
      }
      ranked += 1;
      preprocessed_indices.push(Some(usize::from(v)));
    }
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
        .checked_add(log_blowup)
        .ok_or("preprocessed LDE log height overflow")?;
      let shift = u32::try_from(cap_height.min(max_prep_lde_log))
        .map_err(|_err| "cap shift overflow")?;
      let expected = 1usize.checked_shl(shift).ok_or("cap shift overflow")?;
      if commit.roots().len() != expected {
        return Err(format!(
          "preprocessed commit root count {} != {expected}",
          commit.roots().len()
        ));
      }
    },
    (None, false) => {},
    _ => return Err("preprocessed commit / index presence mismatch".into()),
  }
  r.done()?;
  Ok((preprocessed_commit, preprocessed_indices))
}

/// Decode a compact unpinned transparent Protocol `v6` outer verifying key
/// (`stark_key::try_to_bytes`) without rebuilding any fixed-trace LDEs.
pub fn decode_outer_vk_v6(
  bytes: &[u8],
) -> Result<
  (System<GoldilocksBlake3V6Config>, CommitmentParameters, FriParameters),
  String,
> {
  let mut r = Seg { buf: bytes, pos: 0 };
  let ver = r.u16()?;
  if ver != stark_key::KEY_LAYOUT_VERSION {
    return Err(format!(
      "unexpected transparent outer VK layout version {ver} (expected {})",
      stark_key::KEY_LAYOUT_VERSION
    ));
  }
  if r.u16()? != stark_key::EXTENSION_DEGREE {
    return Err("outer VK extension_degree != 3".into());
  }
  if r.u16()? != stark_key::FRI_BATCHING_TENSOR {
    return Err("outer VK fri_batching != Tensor (1)".into());
  }
  let vk_digest: [u8; 32] = r.take(32)?.try_into().expect("32 bytes");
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
  if pinning != 0 {
    return Err(format!(
      "outer transparent VK must be unpinned (stage_1_pinning=0, got {pinning})"
    ));
  }
  if cp.log_blowup == 0 || cp.log_blowup >= Val::TWO_ADICITY {
    return Err(format!("invalid outer VK log_blowup {}", cp.log_blowup));
  }
  for (phase, bits) in [
    ("commit", fp.commit_proof_of_work_bits),
    ("query", fp.query_proof_of_work_bits),
  ] {
    if bits > stark_key::security::MAX_PROOF_OF_WORK_BITS {
      return Err(format!(
        "outer VK {phase} proof of work of {bits} bits exceeds {}",
        stark_key::security::MAX_PROOF_OF_WORK_BITS
      ));
    }
  }
  let max_log_degree =
    multi_stark::types::v6_max_log_degree(cp.log_blowup, false);
  let n_circuits = usize::from(r.u16()?);
  let mut circuits = Vec::with_capacity(n_circuits);
  for _ in 0..n_circuits {
    circuits.push(decode_circuit_from_seg(
      &mut r,
      cp.log_blowup,
      max_log_degree,
      false,
    )?);
  }
  let computed = compute_vk_digest::<Val, ExtVal3>(&circuits);
  if computed != vk_digest {
    return Err("outer v6 VK digest mismatch".into());
  }
  let (preprocessed_commit, preprocessed_indices) =
    decode_trailer(&mut r, &circuits, cp.log_blowup, cp.cap_height)?;
  let config =
    GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None);
  let system = System {
    config,
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64: [0u8; 64],
  };
  system
    .check_well_formed()
    .map_err(|e| format!("outer v6 system ill-formed: {e}"))?;
  stark_key::admission::admitted_budget(&system)
    .map_err(|e| format!("outer v6 system failed admission: {e}"))?;
  check_outer_numeric_admission(
    &system.circuits,
    cp.log_blowup,
    max_log_degree,
    false,
  )?;
  Ok((system, cp, fp))
}

/// Decode a compact hiding Protocol `v6-zk` outer verifying key
/// (`stark_key::try_to_bytes_zk`) without rebuilding any fixed-trace LDEs.
pub fn decode_outer_vk_v6_zk(
  bytes: &[u8],
) -> Result<
  (System<GoldilocksBlake3V6ZkConfig>, CommitmentParameters, FriParameters),
  String,
> {
  let mut r = Seg { buf: bytes, pos: 0 };
  let ver = r.u16()?;
  if ver != stark_key::ZK_KEY_PROTOCOL_VERSION {
    return Err(format!(
      "unexpected hiding outer VK version {ver} (expected {})",
      stark_key::ZK_KEY_PROTOCOL_VERSION
    ));
  }
  if r.u16()? != stark_key::EXTENSION_DEGREE {
    return Err("hiding outer VK extension_degree != 3".into());
  }
  if r.u16()? != stark_key::FRI_BATCHING_TENSOR {
    return Err("hiding outer VK fri_batching != Tensor (1)".into());
  }
  let vk_digest: [u8; 32] = r.take(32)?.try_into().expect("32 bytes");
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
  let randomizer_width = usize::from(r.u16()?);
  let min_log_degree = usize::from(r.u16()?);
  if randomizer_width != ZK_RANDOMIZER_WIDTH {
    return Err(format!(
      "hiding outer VK randomizer_width {randomizer_width} != required {ZK_RANDOMIZER_WIDTH}"
    ));
  }
  let Some(max_log_degree) =
    multi_stark::types::v6_zk_max_log_degree(cp.log_blowup)
  else {
    return Err(format!(
      "invalid hiding outer VK log_blowup {}",
      cp.log_blowup
    ));
  };
  if cp.log_blowup < 3 {
    return Err(format!(
      "invalid hiding outer VK log_blowup {}",
      cp.log_blowup
    ));
  }
  for (phase, bits) in [
    ("commit", fp.commit_proof_of_work_bits),
    ("query", fp.query_proof_of_work_bits),
  ] {
    if bits > stark_key::security::MAX_PROOF_OF_WORK_BITS {
      return Err(format!(
        "hiding outer VK {phase} proof of work of {bits} bits exceeds {}",
        stark_key::security::MAX_PROOF_OF_WORK_BITS
      ));
    }
  }
  let eff_log_arity = if fp.max_log_arity == 0 { 1 } else { fp.max_log_arity };
  if eff_log_arity >= usize::BITS as usize {
    return Err(format!(
      "hiding outer VK max_log_arity {} overflows min_log_degree",
      fp.max_log_arity
    ));
  }
  let eff_log_arity_u32 = u32::try_from(eff_log_arity).map_err(|_err| {
    format!(
      "hiding outer VK max_log_arity {} overflows min_log_degree",
      fp.max_log_arity
    )
  })?;
  let min_rows = fp
    .num_queries
    .checked_shl(eff_log_arity_u32)
    .and_then(|v| v.checked_add(2 * usize::from(stark_key::EXTENSION_DEGREE)))
    .and_then(usize::checked_next_power_of_two)
    .ok_or("hiding outer VK min_log_degree overflow")?;
  let expected_min_ld = min_rows.trailing_zeros() as usize;
  if expected_min_ld > max_log_degree {
    return Err(format!(
      "hiding outer VK derived min_log_degree {expected_min_ld} exceeds max_log_degree {max_log_degree}"
    ));
  }
  if expected_min_ld != min_log_degree {
    return Err(format!(
      "hiding outer VK min_log_degree {min_log_degree} != derived {expected_min_ld}"
    ));
  }
  let n_circuits = usize::from(r.u16()?);
  let mut circuits = Vec::with_capacity(n_circuits);
  for _ in 0..n_circuits {
    circuits.push(decode_circuit_from_seg(
      &mut r,
      cp.log_blowup,
      max_log_degree,
      true,
    )?);
  }
  let computed = compute_vk_digest_with_domain::<Val, ExtVal3>(
    &circuits,
    Blake3Domain::ZkVerifyingKey,
  );
  if computed != vk_digest {
    return Err("outer v6-zk VK digest mismatch".into());
  }
  let (preprocessed_commit, preprocessed_indices) =
    decode_trailer(&mut r, &circuits, cp.log_blowup + 1, cp.cap_height)?;
  let config = GoldilocksBlake3V6ZkConfig::with_options(
    cp,
    fp,
    FriBatching::Tensor,
    randomizer_width,
    None,
  );
  if config.min_log_degree() != min_log_degree {
    return Err(format!(
      "hiding outer VK min_log_degree {min_log_degree} != derived {}",
      config.min_log_degree()
    ));
  }
  let system = System {
    config,
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64: [0u8; 64],
  };
  system
    .check_well_formed()
    .map_err(|e| format!("outer v6-zk system ill-formed: {e}"))?;
  check_outer_numeric_admission(
    &system.circuits,
    cp.log_blowup,
    max_log_degree,
    true,
  )?;
  Ok((system, cp, fp))
}

enum PinnedOuterSystem {
  Transparent(System<GoldilocksBlake3V6Config>),
  Zk(System<GoldilocksBlake3V6ZkConfig>),
}

/// Fast, zero-LDE verifier for `LeanTiling2V1` envelopes loaded directly from
/// compact pinned outer VK bytes (`try_to_bytes` / `try_to_bytes_zk`) and a
/// [`Tiling2ClaimShape`].
pub struct Tiling2PinnedVkVerifier {
  mode: ShrinkMode,
  params: OuterFriParams,
  claim_shape: Tiling2ClaimShape,
  vk_bytes: Vec<u8>,
  system: PinnedOuterSystem,
}

impl Tiling2PinnedVkVerifier {
  /// Construct a pinned-VK verifier directly from compact outer VK bytes.
  pub fn from_vk_bytes(
    mode: ShrinkMode,
    params: OuterFriParams,
    vk_bytes: Vec<u8>,
    claim_shape: Tiling2ClaimShape,
    enforce_security_floor: bool,
  ) -> Result<Self, String> {
    if enforce_security_floor {
      params.check()?;
    }
    let expected_cp = params.commitment();
    let expected_fp = params.fri();
    let params_match = |cp: CommitmentParameters, fp: FriParameters| {
      cp.log_blowup == expected_cp.log_blowup
        && cp.cap_height == expected_cp.cap_height
        && fp.log_final_poly_len == expected_fp.log_final_poly_len
        && fp.max_log_arity == expected_fp.max_log_arity
        && fp.num_queries == expected_fp.num_queries
        && fp.commit_proof_of_work_bits == expected_fp.commit_proof_of_work_bits
        && fp.query_proof_of_work_bits == expected_fp.query_proof_of_work_bits
    };
    let system = match mode {
      ShrinkMode::Stark128 => {
        let (sys, cp, fp) = decode_outer_vk_v6(&vk_bytes)?;
        if !params_match(cp, fp) {
          return Err(
            "compact v6 outer VK parameters disagree with expected OuterFriParams"
              .into(),
          );
        }
        PinnedOuterSystem::Transparent(sys)
      },
      ShrinkMode::Stark128Zk => {
        let (sys, cp, fp) = decode_outer_vk_v6_zk(&vk_bytes)?;
        if !params_match(cp, fp) {
          return Err(
            "compact v6-zk outer VK parameters disagree with expected OuterFriParams"
              .into(),
          );
        }
        PinnedOuterSystem::Zk(sys)
      },
    };
    Ok(Self { mode, params, claim_shape, vk_bytes, system })
  }

  pub fn claim_shape(&self) -> &Tiling2ClaimShape {
    &self.claim_shape
  }

  pub fn vk_bytes(&self) -> &[u8] {
    &self.vk_bytes
  }

  pub fn num_circuits(&self) -> usize {
    match &self.system {
      PinnedOuterSystem::Transparent(s) => s.circuits.len(),
      PinnedOuterSystem::Zk(s) => s.circuits.len(),
    }
  }

  pub fn system_vk_digest(&self) -> [u8; 32] {
    match &self.system {
      PinnedOuterSystem::Transparent(s) => s.vk_digest,
      PinnedOuterSystem::Zk(s) => s.vk_digest,
    }
  }

  pub fn preprocessed_roots(&self) -> Option<Vec<[u8; 32]>> {
    match &self.system {
      PinnedOuterSystem::Transparent(s) => {
        s.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
      PinnedOuterSystem::Zk(s) => {
        s.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
    }
  }

  pub fn zk_randomizer_width(&self) -> usize {
    match &self.system {
      PinnedOuterSystem::Transparent(_) => 0,
      PinnedOuterSystem::Zk(s) => s.config.randomizer_width(),
    }
  }

  pub fn min_log_degree(&self) -> usize {
    if !self.mode.is_zk() {
      return 0;
    }
    let arity_min = stark_key::security::min_zk_log_degree_for_arity(
      self.params.num_queries,
      3,
      self.params.max_log_arity,
    );
    match &self.system {
      PinnedOuterSystem::Transparent(_) => 0,
      PinnedOuterSystem::Zk(s) => s.config.min_log_degree().max(arity_min),
    }
  }

  /// Decode and verify a `compact-v1` outer proof against `args`, returning
  /// `(expected_narrow_claims, active_circuit_count)`.
  ///
  /// Uses standard full-cap decoding (matching Lean
  /// `OuterCompact.outerAcceptsStrict`, `aiur_shrinker::decode_outer_proof`,
  /// and `Tiling2OuterBackend::prove_packed`) so honest `2^23` production EP1
  /// `LeanTiling2V1` proofs on `balanced` and `compact` are accepted by
  /// default. Call [`Self::verify_compact_proof_qrom64`] to opt in to strict
  /// per-preset 64.0-bit QROM active trace log-degree caps.
  pub fn verify_compact_proof(
    &self,
    args: &[Val],
    proof_bytes: &[u8],
  ) -> Result<(Vec<Vec<Val>>, usize), String> {
    self.verify_compact_proof_with(args, proof_bytes, false)
  }

  /// Decode and verify a `compact-v1` outer proof against `args` while
  /// enforcing the exact per-preset 64.0-bit post-quantum QROM active trace
  /// log-degree cap (`balanced`: `22`/`21`, `fast`: `24`/`23`, `compact`:
  /// `19`/`18`), failing closed if the configured FRI parameters do not match
  /// a proved 64.0-bit outer preset.
  pub fn verify_compact_proof_qrom64(
    &self,
    args: &[Val],
    proof_bytes: &[u8],
  ) -> Result<(Vec<Vec<Val>>, usize), String> {
    self.verify_compact_proof_with(args, proof_bytes, true)
  }

  fn verify_compact_proof_with(
    &self,
    args: &[Val],
    proof_bytes: &[u8],
    require_qrom64: bool,
  ) -> Result<(Vec<Vec<Val>>, usize), String> {
    let claims = self.claim_shape.encode_claims(args)?;
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let cap = stark_key::security::proved_htensor_cap_for_profile(
      self.params.log_blowup,
      self.params.num_queries,
      self.params.max_log_arity,
    );
    match &self.system {
      PinnedOuterSystem::Transparent(sys) => {
        let p = if require_qrom64 {
          compact_codec::decode_v6_qrom64(sys, proof_bytes)?
        } else {
          compact_codec::decode_v6(sys, proof_bytes)?
        };
        if compact_codec::encode_v6(sys, &p)? != proof_bytes {
          return Err(
            "noncanonical compact-v1 encoding in pinned v6 proof".into(),
          );
        }
        check_all_preprocessed_active(sys, &p.active)?;
        stark_key::security::check_shard_htensor_cap(
          sys,
          &p.active,
          &p.log_degrees,
          self.params.log_blowup,
          cap,
        )?;
        sys
          .verify_multiple_claims(&claim_refs, &p)
          .map_err(|e| format!("pinned v6 outer verification failed: {e:?}"))?;
        let active = p.active.iter().filter(|&&a| a).count();
        Ok((claims, active))
      },
      PinnedOuterSystem::Zk(sys) => {
        let p = if require_qrom64 {
          compact_codec::decode_v6_zk_qrom64(sys, proof_bytes)?
        } else {
          compact_codec::decode_v6_zk(sys, proof_bytes)?
        };
        if compact_codec::encode_v6_zk(sys, &p)? != proof_bytes {
          return Err(
            "noncanonical compact-v1 encoding in pinned v6-zk proof".into(),
          );
        }
        check_all_preprocessed_active(sys, &p.active)?;
        stark_key::security::check_shard_htensor_cap(
          sys,
          &p.active,
          &p.log_degrees,
          self.params.log_blowup,
          cap,
        )?;
        sys.verify_multiple_claims(&claim_refs, &p).map_err(|e| {
          format!("pinned v6-zk outer verification failed: {e:?}")
        })?;
        let active = p.active.iter().filter(|&&a| a).count();
        Ok((claims, active))
      },
    }
  }
}

/// Streaming `TraceGenerator` backed by a shared 1x host trace matrix.
///
/// Serves row tiles to both host-spilled and GPU streaming commits so the
/// caller retains the 1x host matrix for `witness_pins` without cloning it.
pub(crate) struct ArcMatrixGenerator(pub(crate) Arc<RowMajorMatrix<Val>>);

impl TraceGenerator<Val> for ArcMatrixGenerator {
  fn height(&self) -> usize {
    self.0.height()
  }

  fn width(&self) -> usize {
    self.0.width()
  }

  fn as_host_matrix_arc(&self) -> Option<Arc<RowMajorMatrix<Val>>> {
    Some(Arc::clone(&self.0))
  }

  fn write_rows(&self, first: usize, output: &mut [Val]) {
    let width = self.0.width();
    let height = self.0.height();
    if width == 0 || output.is_empty() {
      return;
    }
    assert_eq!(output.len() % width, 0, "partial generated row");
    assert!(height > 0, "write_rows on empty matrix");
    let rows = output.len() / width;
    let mut done = 0usize;
    while done < rows {
      let src_row = (first + done) % height;
      let take = (rows - done).min(height - src_row);
      let src_start = src_row * width;
      let dst_start = done * width;
      let cells = take * width;
      output[dst_start..dst_start + cells]
        .copy_from_slice(&self.0.values[src_start..src_start + cells]);
      done += take;
    }
  }

  #[cfg(feature = "cuda")]
  fn write_device_rows(
    &self,
    output: multi_stark::cuda::DeviceTraceView<'_>,
  ) -> Result<(), String> {
    let width = self.0.width();
    let height = self.0.height();
    if output.width() != width {
      return Err(format!(
        "ArcMatrixGenerator width mismatch: tile {} != matrix {}",
        output.width(),
        width
      ));
    }
    let rows = output.rows();
    if width == 0 || rows == 0 {
      return Ok(());
    }
    if height == 0 {
      return Err(
        "ArcMatrixGenerator write_device_rows on empty matrix".into(),
      );
    }
    let first = output.first_row();
    let mut done = 0usize;
    while done < rows {
      let src_row = (first + done) % height;
      let take = (rows - done).min(height - src_row);
      let src_start = src_row * width;
      let dst_start = done * width;
      let cells = take * width;
      output.copy_from_host_slice(
        dst_start,
        &self.0.values[src_start..src_start + cells],
      )?;
      done += take;
    }
    Ok(())
  }

  fn as_host_matrix(&self) -> Option<&RowMajorMatrix<Val>> {
    Some(&self.0)
  }
}

/// Exact parallel barycentric evaluation over 1x host matrices for stage-1
/// pinning without reading spilled LDEs from `ProverData`.
mod pinned_eval {
  use multi_stark::{
    config::ProofConfig,
    p3_matrix::{Matrix, dense::RowMajorMatrix},
    system::{ProverKey, System},
    traits::{
      Algebra, EvaluationDomain, Field, Pcs, TwoAdicField, batch_inverse,
    },
    types::{ExtVal3, GoldilocksBlake3V6Config, Val},
  };
  use rayon::prelude::*;

  const WEIGHT_BLOCK_ROWS: usize = 1 << 10;

  fn row_weights(
    generator: Val,
    shift: Val,
    z: ExtVal3,
    first: usize,
    len: usize,
  ) -> Vec<ExtVal3> {
    let start = shift * generator.exp_u64(first as u64);
    let points: Vec<Val> =
      generator.powers().take(len).map(|power| start * power).collect();
    let differences: Vec<ExtVal3> =
      points.iter().map(|&x| z - ExtVal3::from(x)).collect();
    batch_inverse(&differences)
      .into_iter()
      .zip(points)
      .map(|(inverse, x)| inverse * x)
      .collect()
  }

  /// Evaluate every column of `evals` (over `shift * <g>` in natural order)
  /// at `z` via exact parallel barycentric interpolation.
  pub(super) fn evaluate_columns(
    evals: &RowMajorMatrix<Val>,
    shift: Val,
    z: ExtVal3,
  ) -> Vec<ExtVal3> {
    let height = evals.height();
    let width = evals.width();
    let zero = <ExtVal3 as Algebra<ExtVal3>>::ZERO;
    if height == 0 {
      return vec![zero; width];
    }
    assert!(height.is_power_of_two(), "trace height must be a power of two");
    let log_n = height.trailing_zeros() as usize;
    let generator = Val::two_adic_generator(log_n);
    let block_rows = WEIGHT_BLOCK_ROWS.clamp(1, height);
    let sums = (0..height.div_ceil(block_rows))
      .into_par_iter()
      .fold(
        || vec![zero; width],
        |mut acc, block| {
          let first = block * block_rows;
          let len = block_rows.min(height - first);
          let weights = row_weights(generator, shift, z, first, len);
          for (row, &weight) in weights.iter().enumerate() {
            let start = (first + row) * width;
            let values = &evals.values[start..start + width];
            for (sum, &value) in acc.iter_mut().zip(values) {
              *sum += weight * value;
            }
          }
          acc
        },
      )
      .reduce(
        || vec![zero; width],
        |mut left, right| {
          for (l, r) in left.iter_mut().zip(right) {
            *l += r;
          }
          left
        },
      );
    let shift_pow_n = shift.exp_power_of_2(log_n);
    let factor = (z.exp_power_of_2(log_n) - ExtVal3::from(shift_pow_n))
      * ExtVal3::from((Val::from_usize(height) * shift_pow_n).inverse());
    sums.into_iter().map(|sum| sum * factor).collect()
  }

  /// Evaluate fixed-column values at `point` for active preprocessed circuits,
  /// reading from the 1x host `circuit.preprocessed` matrix whenever retained
  /// instead of touching `ProverData` via `get_evaluations_on_domain`.
  pub(super) fn fixed_values_from_system(
    system: &System<GoldilocksBlake3V6Config>,
    key: &ProverKey<GoldilocksBlake3V6Config>,
    active: &[bool],
    point: ExtVal3,
  ) -> Vec<Option<Vec<ExtVal3>>> {
    let pcs = system.config.pcs();
    let mut cached_by_ptr: std::collections::HashMap<usize, Vec<ExtVal3>> =
      std::collections::HashMap::new();
    active
      .iter()
      .enumerate()
      .map(|(ci, &is_active)| {
        if !is_active || system.preprocessed_indices[ci].is_none() {
          return None;
        }
        if let Some(prep) = system.circuits[ci].preprocessed.as_ref() {
          let ptr_key = std::sync::Arc::as_ptr(prep) as usize;
          if let Some(prev) = cached_by_ptr.get(&ptr_key) {
            return Some(prev.clone());
          }
          let vals = if prep.height() == 0 {
            let zero = <ExtVal3 as Algebra<ExtVal3>>::ZERO;
            vec![zero; prep.width()]
          } else {
            let shift =
              pcs.natural_domain_for_degree(prep.height()).first_point();
            evaluate_columns(prep, shift, point)
          };
          cached_by_ptr.insert(ptr_key, vals.clone());
          Some(vals)
        } else {
          Some(system.fixed_values_at(key, ci, point))
        }
      })
      .collect()
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::p3_field::PrimeCharacteristicRing;

  #[test]
  fn check_all_preprocessed_active_enforces_fixed_active_ok() {
    let params = OuterFriParams::COMPACT_400KB_FAST;
    let cfg = GoldilocksBlake3V6Config::new(params.commitment(), params.fri());
    let (sys, _pk) = System::new(
      cfg,
      [
        CircuitInputs {
          main_width: 2,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 4])),
          ..Default::default()
        },
        CircuitInputs {
          main_width: 2,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 4])),
          ..Default::default()
        },
      ],
    );
    check_all_preprocessed_active(&sys, &[true, true]).unwrap();
    let err = check_all_preprocessed_active(&sys, &[true, false]).unwrap_err();
    assert!(
      err.contains("leaves preprocessed circuit 1 inactive"),
      "unexpected error: {err}"
    );
    let err = check_all_preprocessed_active(&sys, &[false, true]).unwrap_err();
    assert!(
      err.contains("leaves preprocessed circuit 0 inactive"),
      "unexpected error: {err}"
    );
    assert!(check_all_preprocessed_active(&sys, &[true]).is_err());
  }

  #[test]
  fn analyze_wide_unit_lookups_preserves_interior_const_zero_args() {
    let mut code_to_bus = FxHashMap::default();
    let bus_c0 = 100u64;
    let bus_c1 = 101u64;
    code_to_bus.insert(bus_c0, (CALL_TAG, CHUNK_STRIDE + 5, false));
    code_to_bus.insert(bus_c1, (CALL_TAG, 2 * CHUNK_STRIDE + 5, false));

    // Nodes: 0=bus_c0, 1=bus_c1, 2=mult(1), 3=key(var 4), 4=var 0, 5=const 0, 6=var 1, 7=var 2
    let nodes = vec![
      V2WideNode::Const(Val::from_u64(bus_c0)),
      V2WideNode::Const(Val::from_u64(bus_c1)),
      V2WideNode::Const(Val::ONE),
      V2WideNode::Var(4),
      V2WideNode::Var(0),
      V2WideNode::Const(Val::ZERO),
      V2WideNode::Var(1),
      V2WideNode::Var(2),
    ];
    let eval_graph = V2WideGraph {
      width: 5,
      fixed_width: 1,
      nodes,
      lookups: vec![
        // Chunk 0 has an interior Const(0) at slot 1 followed by Var(1) at slot 2.
        (2, vec![0, 3, 4, 5, 6]),
        // Chunk 1 has Var(2) at slot 0 followed by 2 trailing padding Const(0)s.
        (2, vec![1, 3, 7, 5, 5]),
      ],
    };
    let wu = WideUnitSpec {
      chip: "Blake3::compress".into(),
      cap: 16,
      key_base: 10,
      circuit: ParsedCircuit {
        main_width: 5,
        fixed_width: 1,
        constraints: vec![],
        lookups: vec![],
      },
      eval_graph,
    };
    let info = analyze_wide_unit_lookups(&wu, 4, 10, 4, &code_to_bus, &|sub| {
      assert_eq!(sub, 5);
      Ok(4)
    })
    .unwrap();
    assert_eq!(info.chunked_sends.len(), 1);
    assert_eq!(info.chunked_sends[0], (4, 5, 2, vec![4, 5, 6, 7]));
  }

  #[test]
  fn tiling2_claim_shape_enforces_bus_codes_and_uniform_root_key() {
    let args = [Val::ZERO; 16];

    // Valid chunked W=8 (3 chunks, distinct nonzero bus codes, uniform root_key).
    let good_chunked = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 7, 0, 0, 0, 0, 0, 0],
        vec![101, 7, 0, 0, 0, 0, 0, 0],
        vec![102, 7, 0, 0, 0, 0, 0, 0],
      ],
    };
    good_chunked.validate().unwrap();
    assert_eq!(good_chunked.encode_claims(&args).unwrap().len(), 3);

    // Valid unchunked W=20 (1 row, nonzero bus code).
    let good_unchunked = Tiling2ClaimShape {
      shard_width: 20,
      request_template: vec![vec![
        200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      ]],
    };
    good_unchunked.validate().unwrap();
    assert_eq!(good_unchunked.encode_claims(&args).unwrap().len(), 1);

    // Unchunked zero bus_code rejected.
    let zero_unchunked = Tiling2ClaimShape {
      shard_width: 20,
      request_template: vec![vec![0; 20]],
    };
    let err = zero_unchunked.validate().unwrap_err();
    assert!(err.contains("nonzero"), "unexpected error: {err}");
    assert!(zero_unchunked.encode_claims(&args).is_err());

    // Chunked zero bus_code rejected.
    let zero_chunked = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 7, 0, 0, 0, 0, 0, 0],
        vec![0, 7, 0, 0, 0, 0, 0, 0],
        vec![102, 7, 0, 0, 0, 0, 0, 0],
      ],
    };
    let err = zero_chunked.validate().unwrap_err();
    assert!(err.contains("nonzero"), "unexpected error: {err}");
    assert!(zero_chunked.encode_claims(&args).is_err());

    // Chunked duplicate bus_code rejected.
    let dup_bus = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 7, 0, 0, 0, 0, 0, 0],
        vec![100, 7, 0, 0, 0, 0, 0, 0],
        vec![102, 7, 0, 0, 0, 0, 0, 0],
      ],
    };
    let err = dup_bus.validate().unwrap_err();
    assert!(err.contains("duplicates bus_code"), "unexpected error: {err}");
    assert!(dup_bus.encode_claims(&args).is_err());

    // Chunked mismatched root_key rejected.
    let bad_root_key = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 7, 0, 0, 0, 0, 0, 0],
        vec![101, 8, 0, 0, 0, 0, 0, 0],
        vec![102, 7, 0, 0, 0, 0, 0, 0],
      ],
    };
    let err = bad_root_key.validate().unwrap_err();
    assert!(err.contains("root_key"), "unexpected error: {err}");
    assert!(bad_root_key.encode_claims(&args).is_err());

    // Chunked > 4 rows (W=4 -> 8 chunks for 16 args) rejected against outer claim bound.
    let too_many_chunks = Tiling2ClaimShape {
      shard_width: 4,
      request_template: (1..=8u64).map(|b| vec![b, 0, 0, 0]).collect(),
    };
    let err = too_many_chunks.validate().unwrap_err();
    assert!(err.contains("outerBounds.claims (4)"), "unexpected error: {err}");
    assert!(too_many_chunks.encode_claims(&args).is_err());
  }

  /// Build digest-consistent transparent (`v6`) and hiding (`v6-zk`) outer VK
  /// byte encodings for an arbitrary (possibly forged) circuit under
  /// `OuterFriParams::COMPACT_400KB_FAST` (`log_blowup = 4`).
  fn encode_forged_outer_vk_pair(
    circuit: Circuit<Val>,
    preprocessed_commit: Option<Commitment>,
    preprocessed_indices: Vec<Option<usize>>,
  ) -> (Vec<u8>, Vec<u8>) {
    let params = OuterFriParams::COMPACT_400KB_FAST;
    let cp = params.commitment();
    let fp = params.fri();
    let circuits = vec![circuit];

    let v6_digest = compute_vk_digest::<Val, ExtVal3>(&circuits);
    let v6_sys = System {
      config: GoldilocksBlake3V6Config::with_device(
        cp,
        fp,
        FriBatching::Tensor,
        None,
      ),
      circuits,
      preprocessed_commit: preprocessed_commit.clone(),
      preprocessed_indices: preprocessed_indices.clone(),
      vk_digest: v6_digest,
      vk_digest_64: [0u8; 64],
    };
    let v6_bytes =
      stark_key::try_to_bytes(&v6_sys, cp, fp).expect("encode forged v6 VK");
    let circuits = v6_sys.circuits;

    let zk_digest = compute_vk_digest_with_domain::<Val, ExtVal3>(
      &circuits,
      Blake3Domain::ZkVerifyingKey,
    );
    let zk_sys = System {
      config: GoldilocksBlake3V6ZkConfig::with_options(
        cp,
        fp,
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest: zk_digest,
      vk_digest_64: [0u8; 64],
    };
    let zk_bytes = stark_key::try_to_bytes_zk(&zk_sys, cp, fp)
      .expect("encode forged v6-zk VK");
    (v6_bytes, zk_bytes)
  }

  fn valid_outer_circuit_deg3() -> Circuit<Val> {
    let params = OuterFriParams::COMPACT_400KB_FAST;
    let cfg = GoldilocksBlake3V6Config::new(params.commitment(), params.fri());
    let x = Expr::main(0);
    let y = Expr::main(1);
    let one = Expr::constant(Val::ONE);
    let (sys, _pk) = System::new(
      cfg,
      [CircuitInputs {
        main_width: 2,
        constraints: vec![x.clone() * x.clone() * x.clone() - y.clone()],
        lookups: vec![Lookup::pull(one.clone(), vec![one, x, y])],
        lookup_group_size: 3,
        ..Default::default()
      }],
    );
    sys.circuits.into_iter().next().unwrap()
  }

  #[test]
  fn decode_outer_vk_v6_and_zk_accept_valid_and_reject_redteam_forgeries() {
    // 0. Positive round-trip: valid circuit decodes cleanly in both v6 and v6-zk.
    let valid = valid_outer_circuit_deg3();
    assert_eq!(valid.max_constraint_degree(), 3);
    let (v6_ok, zk_ok) = encode_forged_outer_vk_pair(valid, None, vec![None]);
    let (dec_v6, _, _) =
      decode_outer_vk_v6(&v6_ok).expect("valid v6 outer VK must decode");
    let (dec_zk, _, _) =
      decode_outer_vk_v6_zk(&zk_ok).expect("valid v6-zk outer VK must decode");
    assert_eq!(dec_v6.circuits[0].max_constraint_degree(), 3);
    assert_eq!(dec_zk.circuits[0].max_constraint_degree(), 3);

    // 1. Tampered wire max_constraint_degree (2 instead of derived 3).
    let mut bad_deg = valid_outer_circuit_deg3();
    bad_deg.max_constraint_degree = 2;
    let (v6_bad_deg, zk_bad_deg) =
      encode_forged_outer_vk_pair(bad_deg, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_bad_deg).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_bad_deg).err().unwrap();
    assert!(
      err_v6.contains("max_constraint_degree 2 does not match derived 3"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("max_constraint_degree 2 does not match derived 3"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 2. IsTransition^(2^64) degree-overflow chain failing check_quotient_fits.
    let mut is_trans_nodes = Vec::with_capacity(65);
    let mut is_trans_degs = Vec::with_capacity(65);
    is_trans_nodes.push(Node::IsTransition);
    is_trans_degs.push(0u32);
    for i in 1..=64u32 {
      is_trans_nodes.push(Node::Mul(NodeId(i - 1), NodeId(i - 1)));
      is_trans_degs.push(0u32);
    }
    let is_trans_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: is_trans_nodes,
        degrees: is_trans_degs,
        zeros: vec![NodeId(64)],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: 1 + logup_constraint_count(0, 1, 3),
      max_constraint_degree: 1,
    };
    let (v6_trans, zk_trans) =
      encode_forged_outer_vk_pair(is_trans_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_trans).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_trans).err().unwrap();
    assert!(
      err_v6.contains("check_quotient_fits"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("check_quotient_fits"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 3a. Stage2 column referenced inside zeros (Stage2-in-zeros isolation).
    let stage2_zero_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: vec![Node::Var(ColRef {
          source: Source::Stage2,
          index: 0,
          offset: RowOffset::Current,
        })],
        degrees: vec![1],
        zeros: vec![NodeId(0)],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 1,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: 1 + logup_constraint_count(0, 1, 3),
      max_constraint_degree: 1,
    };
    let (v6_s2, zk_s2) =
      encode_forged_outer_vk_pair(stage2_zero_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_s2).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_s2).err().unwrap();
    assert!(err_v6.contains("stage-2 column"), "unexpected v6 error: {err_v6}");
    assert!(
      err_zk.contains("stage-2 column"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 3b. Public node referenced inside zeros (constraintsPlainOk violation).
    let pub_zero_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: vec![Node::Public(0)],
        degrees: vec![0],
        zeros: vec![NodeId(0)],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: 1 + logup_constraint_count(0, 1, 3),
      max_constraint_degree: 1,
    };
    let (v6_pub, zk_pub) =
      encode_forged_outer_vk_pair(pub_zero_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_pub).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_pub).err().unwrap();
    assert!(
      err_v6.contains("constraintsPlainOk"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("constraintsPlainOk"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 4. main_width == 0 rejected.
    let zero_mw_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: vec![],
        degrees: vec![],
        zeros: vec![],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
      main_width: 0,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: logup_constraint_count(0, 1, 3),
      max_constraint_degree: 1,
    };
    let (v6_mw, zk_mw) =
      encode_forged_outer_vk_pair(zero_mw_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_mw).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_mw).err().unwrap();
    assert!(
      err_v6.contains("main_width must be nonzero"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("main_width must be nonzero"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 5. preprocessed_height = 2^31 at log_blowup = 4 exceeds max_log_degree.
    let huge_prep_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: vec![],
        degrees: vec![],
        zeros: vec![],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 1,
      preprocessed_height: 1usize << 31,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: logup_constraint_count(0, 1, 3),
      max_constraint_degree: 1,
    };
    let (v6_prep, zk_prep) = encode_forged_outer_vk_pair(
      huge_prep_circuit,
      Some(Commitment::from(vec![[0u8; 32]])),
      vec![Some(0)],
    );
    let err_v6 = decode_outer_vk_v6(&v6_prep).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_prep).err().unwrap();
    assert!(
      err_v6.contains("preprocessed_height 2^31 exceeds max_log_degree"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("preprocessed_height 2^31 exceeds max_log_degree"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 6. quotient_degree > 2^log_blowup (degree 18 -> quotient_degree 32 > 16 at lb=4).
    let mut deg18_nodes = Vec::with_capacity(6);
    let mut deg18_degs = Vec::with_capacity(6);
    deg18_nodes.push(Node::Var(ColRef {
      source: Source::Main,
      index: 0,
      offset: RowOffset::Current,
    }));
    deg18_degs.push(1u32); // 0: x^1
    deg18_nodes.push(Node::Mul(NodeId(0), NodeId(0)));
    deg18_degs.push(2u32); // 1: x^2
    deg18_nodes.push(Node::Mul(NodeId(1), NodeId(1)));
    deg18_degs.push(4u32); // 2: x^4
    deg18_nodes.push(Node::Mul(NodeId(2), NodeId(2)));
    deg18_degs.push(8u32); // 3: x^8
    deg18_nodes.push(Node::Mul(NodeId(3), NodeId(3)));
    deg18_degs.push(16u32); // 4: x^16
    deg18_nodes.push(Node::Mul(NodeId(4), NodeId(1)));
    deg18_degs.push(18u32); // 5: x^18
    let deg18_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: deg18_nodes,
        degrees: deg18_degs,
        zeros: vec![NodeId(5)],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 18,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 1, 3),
      num_publics: num_publics(3),
      lookup_group_size: 1,
      constraint_count: 1 + logup_constraint_count(0, 1, 3),
      max_constraint_degree: 18,
    };
    let (v6_qd, zk_qd) =
      encode_forged_outer_vk_pair(deg18_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_qd).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_qd).err().unwrap();
    assert!(
      err_v6.contains("requires quotient_degree 32 > 2^4"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("requires quotient_degree 32 > 2^4"),
      "unexpected v6-zk error: {err_zk}"
    );

    // 7. zetaBound > ROUND_BUDGET via unused deep Mul chain (not in zeros).
    // Build degree 2^32 - 1 by summing powers of two 2^0 .. 2^31:
    // nodes 0..=31 have degrees 2^i; nodes 32..=62 accumulate their sum (2^32 - 1).
    let mut zeta_nodes = Vec::with_capacity(63);
    let mut zeta_degs = Vec::with_capacity(63);
    zeta_nodes.push(Node::Var(ColRef {
      source: Source::Main,
      index: 0,
      offset: RowOffset::Current,
    }));
    zeta_degs.push(1u32);
    for i in 1..=31u32 {
      zeta_nodes.push(Node::Mul(NodeId(i - 1), NodeId(i - 1)));
      zeta_degs.push(1u32 << i);
    }
    let mut acc_id = 0u32;
    let mut acc_deg = 1u32;
    for i in 1..=31u32 {
      let next_id = u32::try_from(zeta_nodes.len()).unwrap();
      zeta_nodes.push(Node::Mul(NodeId(acc_id), NodeId(i)));
      acc_deg += 1u32 << i;
      zeta_degs.push(acc_deg);
      acc_id = next_id;
    }
    assert_eq!(acc_deg, u32::MAX);
    let zeta_circuit = Circuit {
      graph: ConstraintGraph {
        nodes: zeta_nodes,
        degrees: zeta_degs,
        zeros: vec![],
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
      main_width: 2,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: stage2_width(0, 4, 3),
      num_publics: num_publics(3),
      lookup_group_size: 4,
      constraint_count: logup_constraint_count(0, 4, 3),
      max_constraint_degree: 1,
    };
    let (v6_zeta, zk_zeta) =
      encode_forged_outer_vk_pair(zeta_circuit, None, vec![None]);
    let err_v6 = decode_outer_vk_v6(&v6_zeta).err().unwrap();
    let err_zk = decode_outer_vk_v6_zk(&zk_zeta).err().unwrap();
    assert!(
      err_v6.contains("failed admission") || err_v6.contains("ROUND_BUDGET"),
      "unexpected v6 error: {err_v6}"
    );
    assert!(
      err_zk.contains("ROUND_BUDGET"),
      "unexpected v6-zk error: {err_zk}"
    );
  }

  /// Build a minimal `Tiling2OuterBackend` shell wrapping an arbitrary
  /// `Tiling2OuterSystem` so `decode_proof` and `decode_proof_qrom64` can be
  /// unit-tested directly across presets without loading external layout files.
  fn test_tiling2_backend_shell(
    mode: ShrinkMode,
    params: OuterFriParams,
    system: Tiling2OuterSystem,
  ) -> Tiling2OuterBackend {
    let layout = Tiling2Layout {
      shard_width: 20,
      shards: 1,
      shard_fixed_width: 0,
      caps: vec![],
      places: 1,
      ids_per_shard: 1,
      bound: 1,
      request: vec![vec![Val::ONE; 20]],
      code_to_bus: FxHashMap::default(),
      bus_to_code: FxHashMap::default(),
      circuits: vec![],
      templates: vec![],
      compact: vec![],
      artifact_blake3: None,
      kind: Tiling2LayoutKind::SingleCircuit(SingleCircuitSpec {
        rows: 16,
        main_width: 2,
        fixed_width: 0,
        constituents: vec![],
        circuit: ParsedCircuit {
          main_width: 2,
          fixed_width: 0,
          constraints: vec![],
          lookups: vec![],
        },
      }),
    };
    let config = Tiling2OuterConfig {
      enforce_security_floor: false,
      ..Tiling2OuterConfig::new(mode, params)
    };
    Tiling2OuterBackend {
      layout,
      fixed: Tiling2FixedMatrices::SingleCircuit(RowMajorMatrix::new(
        vec![],
        0,
      )),
      target_heights: vec![16],
      names: vec!["test".into()],
      config,
      system,
    }
  }

  /// Build a canonical `compact-v1` byte encoding of a structurally valid
  /// single-circuit transparent `v6` proof with active `log_degrees = [ld]`
  /// (zero-filled cryptographic payloads, so `decode_v6` / `encode_v6` round-
  /// trip canonically without allocating a `2^ld` trace).
  fn synthetic_canonical_compact_v6(
    sys: &System<GoldilocksBlake3V6Config>,
    params: OuterFriParams,
    ld: u8,
  ) -> Vec<u8> {
    use multi_stark::prover::{Commitments, Proof};
    use p3_fri::{BatchMultiOpening, CommitPhaseMultiStep, FriProof};
    use p3_merkle_tree::PrunedMerklePaths;

    let c = &sys.circuits[0];
    let s1_pts = 1 + usize::from(sys.opens_next_row(0, Source::Main));
    let qd = c.quotient_degree_for(false);
    let qw = qd * 3;
    let max_log_lde = usize::from(ld) + params.log_blowup;
    let target = params.log_blowup + params.log_final_poly_len;
    let mut rem = max_log_lde - target;
    let mut arities = Vec::new();
    while rem > 0 {
      let step = rem.min(params.max_log_arity);
      arities.push(u8::try_from(step).unwrap());
      rem -= step;
    }
    let cap_roots = 1usize << params.cap_height;
    let zero_comm = || Commitment::from(vec![[0u8; 32]; cap_roots]);
    let mut commit_phase_commits = Vec::with_capacity(arities.len());
    let mut commit_phase_openings = Vec::with_capacity(arities.len());
    let mut cur_log_h = max_log_lde;
    for &la in &arities {
      cur_log_h -= usize::from(la);
      let step_roots = 1usize << params.cap_height.min(cur_log_h);
      commit_phase_commits.push(Commitment::from(vec![[0u8; 32]; step_roots]));
      let sibs = (1usize << usize::from(la)) - 1;
      commit_phase_openings.push(CommitPhaseMultiStep {
        log_arity: la,
        sibling_values: vec![vec![ExtVal3::ZERO; sibs]; params.num_queries],
        opening_proof: PrunedMerklePaths { sibling_hashes: vec![] },
      });
    }
    let input_openings = [c.main_width, c.stage_2_width, qw]
      .into_iter()
      .map(|w| BatchMultiOpening {
        opened_values: vec![vec![vec![Val::ZERO; w]]; params.num_queries],
        opening_proof: PrunedMerklePaths { sibling_hashes: vec![] },
      })
      .collect();
    let proof = Proof::<GoldilocksBlake3V6Config> {
      active: vec![true],
      log_degrees: vec![ld],
      intermediate_accumulators: vec![ExtVal3::ZERO],
      commitments: Commitments {
        stage_1_trace: zero_comm(),
        stage_2_trace: zero_comm(),
        quotient_chunks: zero_comm(),
      },
      stage_1_opened_values: vec![vec![
        vec![ExtVal3::ZERO; c.main_width];
        s1_pts
      ]],
      stage_2_opened_values: vec![vec![
        vec![ExtVal3::ZERO; c.stage_2_width];
        2
      ]],
      quotient_opened_values: vec![vec![vec![ExtVal3::ZERO; qw]]],
      preprocessed_opened_values: None,
      opening_proof: FriProof {
        commit_phase_commits,
        commit_pow_witnesses: vec![Val::ZERO; arities.len()],
        final_poly: vec![ExtVal3::ZERO; 1usize << params.log_final_poly_len],
        query_pow_witness: Val::ZERO,
        input_openings,
        commit_phase_openings,
      },
    };
    compact_codec::encode_v6(sys, &proof)
      .expect("encode synthetic v6 compact proof")
  }

  /// Hiding (`v6-zk`) counterpart of [`synthetic_canonical_compact_v6`].
  fn synthetic_canonical_compact_v6_zk(
    sys: &System<GoldilocksBlake3V6ZkConfig>,
    params: OuterFriParams,
    ld: u8,
  ) -> Vec<u8> {
    use multi_stark::{
      p3_adapter::zk::HidingMultiProof,
      prover::{Commitments, Proof},
    };
    use p3_fri::{BatchMultiOpening, CommitPhaseMultiStep, FriProof};
    use p3_merkle_tree::PrunedMerklePaths;

    let c = &sys.circuits[0];
    let s1_pts = 1 + usize::from(sys.opens_next_row(0, Source::Main));
    let qd = c.quotient_degree_for(true);
    let qw = 2 * qd * 3;
    let rw = sys.config.randomizer_width();
    let max_log_lde = usize::from(ld) + params.log_blowup + 1;
    let target = params.log_blowup + params.log_final_poly_len;
    let mut rem = max_log_lde - target;
    let mut arities = Vec::new();
    while rem > 0 {
      let step = rem.min(params.max_log_arity);
      arities.push(u8::try_from(step).unwrap());
      rem -= step;
    }
    let cap_roots = 1usize << params.cap_height;
    let zero_comm = || Commitment::from(vec![[0u8; 32]; cap_roots]);
    let mut commit_phase_commits = Vec::with_capacity(arities.len());
    let mut commit_phase_openings = Vec::with_capacity(arities.len());
    let mut cur_log_h = max_log_lde;
    for &la in &arities {
      cur_log_h -= usize::from(la);
      let step_roots = 1usize << params.cap_height.min(cur_log_h);
      commit_phase_commits.push(Commitment::from(vec![[0u8; 32]; step_roots]));
      let sibs = (1usize << usize::from(la)) - 1;
      commit_phase_openings.push(CommitPhaseMultiStep {
        log_arity: la,
        sibling_values: vec![vec![ExtVal3::ZERO; sibs]; params.num_queries],
        opening_proof: HidingMultiProof {
          salts: vec![],
          pruned: PrunedMerklePaths { sibling_hashes: vec![] },
        },
      });
    }
    let zero_hiding = || HidingMultiProof {
      salts: vec![],
      pruned: PrunedMerklePaths { sibling_hashes: vec![] },
    };
    let input_openings = vec![
      BatchMultiOpening {
        opened_values: vec![
          vec![vec![Val::ZERO; c.main_width]];
          params.num_queries
        ],
        opening_proof: zero_hiding(),
      },
      BatchMultiOpening {
        opened_values: vec![
          vec![vec![Val::ZERO; c.stage_2_width]];
          params.num_queries
        ],
        opening_proof: zero_hiding(),
      },
      BatchMultiOpening {
        opened_values: vec![
          vec![vec![Val::ZERO; qw], vec![Val::ZERO; rw]];
          params.num_queries
        ],
        opening_proof: zero_hiding(),
      },
    ];
    let proof = Proof::<GoldilocksBlake3V6ZkConfig> {
      active: vec![true],
      log_degrees: vec![ld],
      intermediate_accumulators: vec![ExtVal3::ZERO],
      commitments: Commitments {
        stage_1_trace: zero_comm(),
        stage_2_trace: zero_comm(),
        quotient_chunks: zero_comm(),
      },
      stage_1_opened_values: vec![vec![
        vec![ExtVal3::ZERO; c.main_width];
        s1_pts
      ]],
      stage_2_opened_values: vec![vec![
        vec![ExtVal3::ZERO; c.stage_2_width];
        2
      ]],
      quotient_opened_values: vec![
        vec![vec![ExtVal3::ZERO; qw]],
        vec![vec![ExtVal3::ZERO; rw]],
      ],
      preprocessed_opened_values: None,
      opening_proof: FriProof {
        commit_phase_commits,
        commit_pow_witnesses: vec![Val::ZERO; arities.len()],
        final_poly: vec![ExtVal3::ZERO; 1usize << params.log_final_poly_len],
        query_pow_witness: Val::ZERO,
        input_openings,
        commit_phase_openings,
      },
    };
    compact_codec::encode_v6_zk(sys, &proof)
      .expect("encode synthetic v6-zk compact proof")
  }

  #[test]
  fn tiling2_default_full_cap_vs_qrom64_opt_in_decode_and_verify() {
    let claim_shape = Tiling2ClaimShape {
      shard_width: 20,
      request_template: vec![vec![
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      ]],
    };
    let args = [Val::ZERO; 16];

    // 1. Real proved transparent + ZK proofs on non-preset (zero-PoW) FRI params:
    //    default `decode_proof` / `verify_compact_proof` ACCEPT, while
    //    opt-in `decode_proof_qrom64` / `verify_compact_proof_qrom64` FAIL CLOSED
    //    because the FRI params are not a proved 64.0b outer preset.
    let fast_dev = OuterFriParams {
      log_blowup: 4,
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      cap_height: 0,
      max_log_arity: 3,
      log_final_poly_len: 1,
    };
    let pull_claim_circuit = || {
      let mut claim_exprs = vec![Expr::constant(Val::ONE)];
      for _ in 0..19 {
        claim_exprs.push(Expr::constant(Val::ZERO));
      }
      CircuitInputs {
        main_width: 2,
        constraints: vec![Expr::main(0) - Expr::main(0)],
        lookups: vec![Lookup::pull(Expr::main(1), claim_exprs)],
        lookup_group_size: 1,
        ..Default::default()
      }
    };
    let make_trace = |log_h: usize| {
      let mut data = Val::zero_vec(2 << log_h);
      data[1] = Val::ONE;
      vec![RowMajorMatrix::new(data, 2)]
    };
    let expected_claims = claim_shape.encode_claims(&args).unwrap();
    let expected_refs: Vec<&[Val]> =
      expected_claims.iter().map(Vec::as_slice).collect();

    // Transparent real round-trip (non-preset).
    let (sys_dev_v6, pk_dev_v6) = System::new(
      GoldilocksBlake3V6Config::with_device(
        fast_dev.commitment(),
        fast_dev.fri(),
        FriBatching::Tensor,
        None,
      ),
      [pull_claim_circuit()],
    );
    let s1 = sys_dev_v6.prove_stage_1_streaming(make_trace(4));
    let proof_dev_v6 =
      sys_dev_v6.prove_committed(&pk_dev_v6, &expected_refs, s1);
    let wire_dev_v6 =
      compact_codec::encode_v6(&sys_dev_v6, &proof_dev_v6).unwrap();
    let vk_dev_v6 = stark_key::try_to_bytes(
      &sys_dev_v6,
      fast_dev.commitment(),
      fast_dev.fri(),
    )
    .unwrap();
    let verifier_dev_v6 = Tiling2PinnedVkVerifier::from_vk_bytes(
      ShrinkMode::Stark128,
      fast_dev,
      vk_dev_v6,
      claim_shape.clone(),
      false,
    )
    .unwrap();
    let backend_dev_v6 = test_tiling2_backend_shell(
      ShrinkMode::Stark128,
      fast_dev,
      Tiling2OuterSystem::Transparent {
        system: sys_dev_v6,
        key: None,
        fixed: vec![],
      },
    );
    assert_eq!(backend_dev_v6.decode_proof(&wire_dev_v6).unwrap().1, 1);
    assert!(
      backend_dev_v6
        .decode_proof_qrom64(&wire_dev_v6)
        .err()
        .expect("expected qrom64 rejection on non-preset v6")
        .contains("do not match a proved 64.0b outer preset")
    );
    assert_eq!(
      verifier_dev_v6.verify_compact_proof(&args, &wire_dev_v6).unwrap().1,
      1
    );
    assert!(
      verifier_dev_v6
        .verify_compact_proof_qrom64(&args, &wire_dev_v6)
        .unwrap_err()
        .contains("do not match a proved 64.0b outer preset")
    );

    // Hiding ZK real round-trip (non-preset).
    let (sys_dev_zk, pk_dev_zk) = System::new(
      GoldilocksBlake3V6ZkConfig::with_options(
        fast_dev.commitment(),
        fast_dev.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      [pull_claim_circuit()],
    );
    let zk_log = sys_dev_zk.config.min_log_degree().max(4);
    let s1_zk = sys_dev_zk.prove_stage_1_streaming(make_trace(zk_log));
    let proof_dev_zk =
      sys_dev_zk.prove_committed(&pk_dev_zk, &expected_refs, s1_zk);
    let wire_dev_zk =
      compact_codec::encode_v6_zk(&sys_dev_zk, &proof_dev_zk).unwrap();
    let vk_dev_zk = stark_key::try_to_bytes_zk(
      &sys_dev_zk,
      fast_dev.commitment(),
      fast_dev.fri(),
    )
    .unwrap();
    let verifier_dev_zk = Tiling2PinnedVkVerifier::from_vk_bytes(
      ShrinkMode::Stark128Zk,
      fast_dev,
      vk_dev_zk,
      claim_shape.clone(),
      false,
    )
    .unwrap();
    let backend_dev_zk = test_tiling2_backend_shell(
      ShrinkMode::Stark128Zk,
      fast_dev,
      Tiling2OuterSystem::Zk { system: sys_dev_zk, key: None, fixed: vec![] },
    );
    assert_eq!(backend_dev_zk.decode_proof(&wire_dev_zk).unwrap().1, 1);
    assert!(
      backend_dev_zk
        .decode_proof_qrom64(&wire_dev_zk)
        .err()
        .expect("expected qrom64 rejection on non-preset v6-zk")
        .contains("do not match a proved 64.0b outer ZK preset")
    );
    assert_eq!(
      verifier_dev_zk.verify_compact_proof(&args, &wire_dev_zk).unwrap().1,
      1
    );
    assert!(
      verifier_dev_zk
        .verify_compact_proof_qrom64(&args, &wire_dev_zk)
        .unwrap_err()
        .contains("do not match a proved 64.0b outer ZK preset")
    );

    // 2. Per-preset QROM64 boundary tests across ALL 6 proved outer presets
    //    (balanced: 22/21, fast: 24/23, compact: 19/18), including explicit
    //    Finding-10 regression check: honest `log_degree = 23` proofs on
    //    `balanced` and `compact` MUST be accepted by default `decode_proof` /
    //    past decoding in `verify_compact_proof`, and rejected ONLY by
    //    `decode_proof_qrom64` / `verify_compact_proof_qrom64`.
    let presets = [
      (false, OuterFriParams::COMPACT_400KB_BALANCED, 22u8),
      (true, OuterFriParams::COMPACT_400KB_BALANCED, 21u8),
      (false, OuterFriParams::COMPACT_400KB_FAST, 24u8),
      (true, OuterFriParams::COMPACT_400KB_FAST, 23u8),
      (false, OuterFriParams::ULTRA_COMPACT_400KB_ZK, 19u8),
      (true, OuterFriParams::ULTRA_COMPACT_400KB_ZK, 18u8),
    ];
    for (zk, params, qrom_cap) in presets {
      let over_cap = qrom_cap + 1;
      if !zk {
        let (sys, _pk) = System::new(
          GoldilocksBlake3V6Config::with_device(
            params.commitment(),
            params.fri(),
            FriBatching::Tensor,
            None,
          ),
          [pull_claim_circuit()],
        );
        let wire_at_cap =
          synthetic_canonical_compact_v6(&sys, params, qrom_cap);
        let wire_over_cap =
          synthetic_canonical_compact_v6(&sys, params, over_cap);
        let wire_23 = synthetic_canonical_compact_v6(&sys, params, 23);
        let vk_bytes =
          stark_key::try_to_bytes(&sys, params.commitment(), params.fri())
            .unwrap();
        let verifier = Tiling2PinnedVkVerifier::from_vk_bytes(
          ShrinkMode::Stark128,
          params,
          vk_bytes,
          claim_shape.clone(),
          true,
        )
        .unwrap();
        let backend = test_tiling2_backend_shell(
          ShrinkMode::Stark128,
          params,
          Tiling2OuterSystem::Transparent {
            system: sys,
            key: None,
            fixed: vec![],
          },
        );

        // Default decode accepts at-cap, over-cap, and 2^23!
        assert_eq!(backend.decode_proof(&wire_at_cap).unwrap().1, 1);
        assert_eq!(backend.decode_proof(&wire_over_cap).unwrap().1, 1);
        assert_eq!(backend.decode_proof(&wire_23).unwrap().1, 1);

        // Opt-in QROM64 decode accepts at-cap and rejects over-cap!
        assert_eq!(backend.decode_proof_qrom64(&wire_at_cap).unwrap().1, 1);
        let err = backend
          .decode_proof_qrom64(&wire_over_cap)
          .err()
          .expect("expected qrom64 over-cap error");
        assert!(
          err.contains(&format!(
            "log_degree {over_cap} exceeds max_log_degree cap {qrom_cap}"
          )),
          "unexpected qrom64 over-cap error: {err}"
        );

        // Pinned verifier default gets past decoding on ld=23 (fails only crypto check).
        let def_err =
          verifier.verify_compact_proof(&args, &wire_23).unwrap_err();
        assert!(
          def_err.contains("pinned v6 outer verification failed"),
          "default verify_compact_proof must not reject ld=23 at cap gate: {def_err}"
        );
        // Pinned verifier qrom64 accepts at-cap past cap gate (fails only crypto check)
        // and rejects over-cap at the cap gate!
        let ok_cap_err = verifier
          .verify_compact_proof_qrom64(&args, &wire_at_cap)
          .unwrap_err();
        assert!(
          ok_cap_err.contains("pinned v6 outer verification failed"),
          "qrom64 at-cap should pass cap gate: {ok_cap_err}"
        );
        let bad_cap_err = verifier
          .verify_compact_proof_qrom64(&args, &wire_over_cap)
          .unwrap_err();
        assert!(
          bad_cap_err.contains(&format!(
            "log_degree {over_cap} exceeds max_log_degree cap {qrom_cap}"
          )),
          "unexpected pinned qrom64 over-cap error: {bad_cap_err}"
        );
      } else {
        let (sys, _pk) = System::new(
          GoldilocksBlake3V6ZkConfig::with_options(
            params.commitment(),
            params.fri(),
            FriBatching::Tensor,
            ZK_RANDOMIZER_WIDTH,
            None,
          ),
          [pull_claim_circuit()],
        );
        let wire_at_cap =
          synthetic_canonical_compact_v6_zk(&sys, params, qrom_cap);
        let wire_over_cap =
          synthetic_canonical_compact_v6_zk(&sys, params, over_cap);
        let wire_23 = synthetic_canonical_compact_v6_zk(&sys, params, 23);
        let vk_bytes =
          stark_key::try_to_bytes_zk(&sys, params.commitment(), params.fri())
            .unwrap();
        let verifier = Tiling2PinnedVkVerifier::from_vk_bytes(
          ShrinkMode::Stark128Zk,
          params,
          vk_bytes,
          claim_shape.clone(),
          true,
        )
        .unwrap();
        let backend = test_tiling2_backend_shell(
          ShrinkMode::Stark128Zk,
          params,
          Tiling2OuterSystem::Zk { system: sys, key: None, fixed: vec![] },
        );

        // Default decode accepts at-cap, over-cap, and 2^23!
        assert_eq!(backend.decode_proof(&wire_at_cap).unwrap().1, 1);
        assert_eq!(backend.decode_proof(&wire_over_cap).unwrap().1, 1);
        assert_eq!(backend.decode_proof(&wire_23).unwrap().1, 1);

        // Opt-in QROM64 decode accepts at-cap and rejects over-cap!
        assert_eq!(backend.decode_proof_qrom64(&wire_at_cap).unwrap().1, 1);
        let err = backend
          .decode_proof_qrom64(&wire_over_cap)
          .err()
          .expect("expected qrom64 over-cap error");
        assert!(
          err.contains(&format!(
            "log_degree {over_cap} exceeds max_log_degree cap {qrom_cap}"
          )),
          "unexpected qrom64 zk over-cap error: {err}"
        );

        // Pinned verifier default gets past decoding on ld=23 (fails only crypto check).
        let def_err =
          verifier.verify_compact_proof(&args, &wire_23).unwrap_err();
        assert!(
          def_err.contains("pinned v6-zk outer verification failed"),
          "default verify_compact_proof (zk) must not reject ld=23 at cap gate: {def_err}"
        );
        // Pinned verifier qrom64 accepts at-cap past cap gate and rejects over-cap at cap gate!
        let ok_cap_err = verifier
          .verify_compact_proof_qrom64(&args, &wire_at_cap)
          .unwrap_err();
        assert!(
          ok_cap_err.contains("pinned v6-zk outer verification failed"),
          "qrom64 zk at-cap should pass cap gate: {ok_cap_err}"
        );
        let bad_cap_err = verifier
          .verify_compact_proof_qrom64(&args, &wire_over_cap)
          .unwrap_err();
        assert!(
          bad_cap_err.contains(&format!(
            "log_degree {over_cap} exceeds max_log_degree cap {qrom_cap}"
          )),
          "unexpected pinned qrom64 zk over-cap error: {bad_cap_err}"
        );
      }
    }
  }

  /// Finding 18A regression: `Tiling2OuterBackend::new` MUST reject
  /// `OuterFriParams::COMPACT_400KB_FAST` whenever `stage_1_pinning = true`
  /// (both with `enforce_security_floor = true` and `false`), while accepting
  /// `COMPACT_400KB_FAST` for unpinned terminal hops (`stage_1_pinning = false`)
  /// and accepting `COMPACT_400KB_BALANCED` (`L = 8`) and `ULTRA_COMPACT_400KB_ZK`
  /// (`L = 10`) with `stage_1_pinning = true` and exact preset row budgets.
  #[test]
  fn tiling2_pinned_rejects_fast_and_accepts_balanced_ultra_while_unpinned_accepts_fast()
   {
    let rows = 1usize << 9;
    let mk_layout = || Tiling2Layout {
      shard_width: 20,
      shards: 1,
      shard_fixed_width: 0,
      caps: vec![],
      places: rows,
      ids_per_shard: 1,
      bound: 1,
      request: vec![vec![Val::ONE; 20]],
      code_to_bus: FxHashMap::default(),
      bus_to_code: FxHashMap::default(),
      circuits: vec![],
      templates: vec![],
      compact: vec![],
      artifact_blake3: None,
      kind: Tiling2LayoutKind::SingleCircuit(SingleCircuitSpec {
        rows,
        main_width: 2,
        fixed_width: 1,
        constituents: vec![],
        circuit: ParsedCircuit {
          main_width: 2,
          fixed_width: 1,
          constraints: vec![Expr::main(0) - Expr::main(1)],
          lookups: vec![],
        },
      }),
    };
    let mk_fixed = || {
      Tiling2FixedMatrices::SingleCircuit(RowMajorMatrix::new(
        vec![Val::ZERO; rows],
        1,
      ))
    };

    // Pinned COMPACT_400KB_FAST MUST fail under both enforce_security_floor=true and false.
    for enforce_security_floor in [true, false] {
      let cfg = Tiling2OuterConfig {
        stage_1_pinning: true,
        keep_prover_key: false,
        enforce_security_floor,
        ..Tiling2OuterConfig::new(
          ShrinkMode::Stark128,
          OuterFriParams::COMPACT_400KB_FAST,
        )
      };
      let err = Tiling2OuterBackend::new(mk_layout(), mk_fixed(), cfg)
        .err()
        .expect("pinned COMPACT_400KB_FAST must be rejected");
      assert!(
        err.contains("compact400KBFast") || err.contains("COMPACT_400KB_FAST"),
        "enforce={enforce_security_floor}: unexpected error: {err}"
      );
    }

    // Unpinned terminal COMPACT_400KB_FAST MUST be accepted.
    let unpinned_fast_cfg = Tiling2OuterConfig {
      stage_1_pinning: false,
      keep_prover_key: false,
      enforce_security_floor: true,
      ..Tiling2OuterConfig::new(
        ShrinkMode::Stark128,
        OuterFriParams::COMPACT_400KB_FAST,
      )
    };
    let unpinned_fast =
      Tiling2OuterBackend::new(mk_layout(), mk_fixed(), unpinned_fast_cfg)
        .expect("unpinned terminal COMPACT_400KB_FAST must succeed");
    assert!(!unpinned_fast.config().stage_1_pinning);

    // Pinned COMPACT_400KB_BALANCED (L=8, C(8,2)=28) and ULTRA_COMPACT_400KB_ZK
    // (L=10, C(10,2)=45) MUST succeed with exact preset row budgets.
    for (params, expected_pairs) in [
      (OuterFriParams::COMPACT_400KB_BALANCED, 28u128),
      (OuterFriParams::ULTRA_COMPACT_400KB_ZK, 45u128),
    ] {
      let cfg = Tiling2OuterConfig {
        stage_1_pinning: true,
        keep_prover_key: false,
        enforce_security_floor: true,
        ..Tiling2OuterConfig::new(ShrinkMode::Stark128, params)
      };
      let backend = Tiling2OuterBackend::new(mk_layout(), mk_fixed(), cfg)
        .unwrap_or_else(|e| panic!("pinned {params:?} must succeed: {e}"));
      match &backend.system {
        Tiling2OuterSystem::Transparent { system, .. } => {
          assert!(system.config.stage_1_pinning());
          let budget = system
            .config
            .batch_row_budget()
            .expect("pinned tiling2 backend must set batch_row_budget");
          assert_eq!(
            budget.rows,
            stark_key::admission::ROUND_BUDGET / expected_pairs
          );
        },
        Tiling2OuterSystem::Zk { .. } => unreachable!(),
      }
    }
  }

  #[test]
  fn arc_matrix_generator_writes_and_wraps_rows() {
    let values: Vec<Val> = (1..=12u64).map(Val::from_u64).collect();
    let mat = Arc::new(RowMajorMatrix::new(values.clone(), 3));
    let generator = ArcMatrixGenerator(Arc::clone(&mat));
    assert_eq!(generator.height(), 4);
    assert_eq!(generator.width(), 3);

    let mut full = vec![Val::ZERO; 12];
    generator.write_rows(0, &mut full);
    assert_eq!(full, values);

    let mut wrapped = vec![Val::ZERO; 15];
    generator.write_rows(3, &mut wrapped);
    let expected: Vec<Val> =
      [10, 11, 12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
        .into_iter()
        .map(Val::from_u64)
        .collect();
    assert_eq!(wrapped, expected);

    let mut empty = Vec::new();
    generator.write_rows(0, &mut empty);
  }

  #[test]
  fn pinned_eval_matches_horner_polynomials() {
    fn horner(coeffs: &[u64], x: ExtVal3) -> ExtVal3 {
      coeffs
        .iter()
        .rev()
        .fold(ExtVal3::ZERO, |acc, &c| acc * x + ExtVal3::from_u64(c))
    }

    let columns = [[1u64, 2, 3, 4], [5, 0, 0, 9]];
    let z =
      ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)]);
    let expected: Vec<ExtVal3> = columns.iter().map(|c| horner(c, z)).collect();
    let g = Val::two_adic_generator(2);
    for shift in [Val::ONE, Val::from_u64(7)] {
      let mut values = Vec::new();
      let mut x = shift;
      for _ in 0..4 {
        for c in &columns {
          let y = c
            .iter()
            .rev()
            .fold(Val::ZERO, |acc, &k| acc * x + Val::from_u64(k));
          values.push(y);
        }
        x *= g;
      }
      let mat = RowMajorMatrix::new(values, 2);
      assert_eq!(pinned_eval::evaluate_columns(&mat, shift, z), expected);
    }
  }

  #[test]
  fn function_has_depth_flags_only_recursive_functions() {
    use aiur::trace::{Chip, ChipDepth, FunctionPlan};

    let chip = |name: &str, depth_col: Option<usize>| Chip {
      name: name.into(),
      width: 4,
      activation: 3,
      inputs: vec![0],
      output: vec![],
      constraints: vec![],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth { column: depth_col, rank: 0, slots: vec![] },
    };
    let func = |name: &str, chip_name: &str| FunctionPlan {
      name: name.into(),
      chip: chip_name.into(),
      witnesses: 0,
      inputs: vec![0],
      output: vec![],
      steps: vec![],
      writes: vec![],
    };
    let artifact = TraceArtifact {
      version: 1,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      functions: vec![
        func("plain_fn", "plain_chip"),
        func("rec_fn", "rec_chip"),
      ],
      chips: vec![chip("plain_chip", None), chip("rec_chip", Some(2))],
      groups: vec![],
      vectorized: vec![],
    };
    let flags = function_has_depth(&artifact).unwrap();
    assert_eq!(flags, vec![false, true]);
    assert!(!flags.get(2).copied().unwrap_or(false));

    let bad = TraceArtifact {
      functions: vec![func("orphan", "missing_chip")],
      ..artifact
    };
    assert!(function_has_depth(&bad).is_err());
  }

  #[test]
  fn read_fixed_block_prefix_decodes_all_lengths_and_validates() {
    let encode_block = |rows: u64, width: u64, entries: &[(u8, &[u8])]| {
      let mut buf = Vec::new();
      buf.extend_from_slice(FIXED_MAGIC);
      buf.extend_from_slice(&rows.to_le_bytes());
      buf.extend_from_slice(&width.to_le_bytes());
      for &(len, payload) in entries {
        buf.push(len);
        buf.extend_from_slice(payload);
      }
      buf
    };

    let max_field = (Val::ORDER_U64 - 1).to_le_bytes();
    let entries: Vec<(u8, Vec<u8>, u64)> = vec![
      (0, vec![], 0),
      (1, vec![0x7f], 0x7f),
      (2, vec![0x34, 0x12], 0x1234),
      (3, vec![0x56, 0x34, 0x12], 0x12_3456),
      (4, vec![0x78, 0x56, 0x34, 0x12], 0x1234_5678),
      (5, vec![0x9a, 0x78, 0x56, 0x34, 0x12], 0x12_3456_789a),
      (6, vec![0xbc, 0x9a, 0x78, 0x56, 0x34, 0x12], 0x1234_5678_9abc),
      (
        7,
        vec![0xde, 0xbc, 0x9a, 0x78, 0x56, 0x34, 0x12],
        0x0012_3456_789a_bcde,
      ),
      (8, max_field.to_vec(), Val::ORDER_U64 - 1),
      (1, vec![0x00], 0),
    ];
    let raw_pairs: Vec<(u8, &[u8])> =
      entries.iter().map(|(l, b, _)| (*l, b.as_slice())).collect();
    let mut bytes = encode_block(2, 5, &raw_pairs);
    let expected_used = bytes.len();
    bytes.extend_from_slice(&[0xaa, 0xbb]);

    let (mat, used) = read_fixed_block_prefix(&bytes).unwrap();
    assert_eq!(used, expected_used);
    assert_eq!(mat.height(), 2);
    assert_eq!(mat.width(), 5);
    let expected_vals: Vec<Val> =
      entries.iter().map(|(_, _, v)| Val::from_u64(*v)).collect();
    assert_eq!(mat.values, expected_vals);

    // Trailing bytes rejected by read_single_fixed_block.
    assert!(read_single_fixed_block(&bytes, 2, 5).is_err());
    assert_eq!(
      read_single_fixed_block(&bytes[..expected_used], 2, 5).unwrap().values,
      expected_vals
    );

    // Non-canonical Goldilocks value (>= Val::ORDER_U64) rejected.
    let mod_bytes = Val::ORDER_U64.to_le_bytes();
    let bad_mod = encode_block(1, 1, &[(8, &mod_bytes)]);
    assert!(
      read_fixed_block_prefix(&bad_mod)
        .unwrap_err()
        .contains("Goldilocks modulus")
    );

    // Length > 8 rejected.
    let bad_len = encode_block(1, 1, &[(9, &[0; 9])]);
    assert!(
      read_fixed_block_prefix(&bad_len).unwrap_err().contains("malformed")
    );

    // Truncated entry payload rejected.
    let bad_trunc = encode_block(1, 1, &[(4, &[1, 2])]);
    assert!(
      read_fixed_block_prefix(&bad_trunc).unwrap_err().contains("malformed")
    );
  }

  #[test]
  fn wide_rows_view_and_eval_into_reuse_buffers_exactly() {
    let matrix = TraceMatrix {
      chip: "test_chip".into(),
      width: 2,
      height: 4,
      unpadded_height: 3,
      values: vec![
        Val::from_u64(3),
        Val::from_u64(5),
        Val::from_u64(7),
        Val::from_u64(11),
        Val::from_u64(13),
        Val::from_u64(17),
        Val::ZERO,
        Val::ZERO,
      ],
      multiplicities: vec![1, 2, 0, 0],
    };
    let view = WideRowsView::new(&matrix, "chip", "test_chip").unwrap();
    assert_eq!(view.len(), 3);
    assert_eq!(view.cell(0, 0), Some(Val::from_u64(3)));
    assert_eq!(view.cell(0, 1), Some(Val::from_u64(5)));
    assert_eq!(view.cell(0, 2), Some(Val::from_u64(1)));
    assert_eq!(view.cell(0, 3), None);
    assert_eq!(view.cell(3, 0), None);

    let tmpl = V2Template {
      slots: vec![
        V2Slot::Column(0),
        V2Slot::Column(1),
        V2Slot::Column(2),
        V2Slot::Sum {
          k: Val::from_u64(1),
          terms: vec![
            V2Term::Prod(Val::from_u64(2), 0, 1),
            V2Term::Lin(Val::ONE, 2),
          ],
        },
      ],
      rows: Vec::new(),
    };
    let mut slot_vals = Vec::new();
    for (r, expected_sum) in [
      (0usize, 1 + 2 * 3 * 5 + 1),
      (1, 1 + 2 * 7 * 11 + 2),
      (2, 1 + 2 * 13 * 17),
    ] {
      v2_eval_slots_into(&tmpl, Some(&view), &[r], 3, &mut slot_vals).unwrap();
      assert_eq!(slot_vals[3], Val::from_u64(expected_sum));
    }

    let graph = V2WideGraph {
      width: 3,
      fixed_width: 1,
      nodes: vec![
        V2WideNode::Var(0),
        V2WideNode::Var(1),
        V2WideNode::Var(2),
        V2WideNode::Var(3),
        V2WideNode::Mul(0, 1),
        V2WideNode::Add(4, 2),
        V2WideNode::Add(5, 3),
      ],
      lookups: Vec::new(),
    };
    let mut full = vec![Val::ZERO; 4];
    let mut wide_vals = Vec::new();
    for (r, key) in [(0usize, 100u64), (1, 101), (2, 102)] {
      view.copy_row_into(r, &mut full);
      full[3] = Val::from_u64(key);
      eval_v2_wide_into(&graph, &full, &mut wide_vals);
      let a = matrix.row(r)[0].as_canonical_u64();
      let b = matrix.row(r)[1].as_canonical_u64();
      let m = matrix.multiplicities[r];
      assert_eq!(wide_vals[6], Val::from_u64(a * b + m + key));
    }
  }

  #[test]
  fn inline_vals_and_sharded_key_map_preserve_exact_lookup_and_dedup() {
    let short: Vec<Val> = (1..=10).map(Val::from_u64).collect();
    let long: Vec<Val> = (1..=20).map(Val::from_u64).collect();
    let k_short = InlineVals::<16>::from_slice(&short);
    let k_long = InlineVals::<16>::from_slice(&long);
    assert!(matches!(k_short, InlineVals::Inline { .. }));
    assert!(matches!(k_long, InlineVals::Heap(_)));
    assert_eq!(k_short.as_slice(), short.as_slice());
    assert_eq!(k_long.as_slice(), long.as_slice());

    let mut chunk0: Vec<Vec<(InlineVals<16>, Val, usize, usize)>> =
      (0..KEY_MAP_SHARDS).map(|_| Vec::new()).collect();
    let mut chunk1: Vec<Vec<(InlineVals<16>, Val, usize, usize)>> =
      (0..KEY_MAP_SHARDS).map(|_| Vec::new()).collect();
    let b_short = fx_hash_vals(&short) & (KEY_MAP_SHARDS - 1);
    let b_long = fx_hash_vals(&long) & (KEY_MAP_SHARDS - 1);
    chunk0[b_short].push((k_short.clone(), Val::from_u64(10), 2, 1));
    chunk0[b_long].push((k_long.clone(), Val::from_u64(20), 5, 1));
    // Duplicate of `short` in later chunk must map to row 2's id (10) and record (2, 9).
    chunk1[b_short].push((k_short, Val::from_u64(99), 9, 1));

    let (map, dups) =
      ShardedPayloadKeyMap::build_from_chunks(vec![chunk0, chunk1], "test")
        .unwrap();
    assert_eq!(map.get(&short), Some(&Val::from_u64(10)));
    assert_eq!(map.get(&long), Some(&Val::from_u64(20)));
    assert_eq!(map.get(&[Val::from_u64(42)]), None);
    assert_eq!(dups, vec![(2, 9)]);
  }

  #[test]
  fn verifying_key_bytes_for_matches_fresh_backend_across_profiles() {
    let rows = 512usize;
    let mk_layout = || Tiling2Layout {
      shard_width: 20,
      shards: 1,
      shard_fixed_width: 0,
      caps: vec![],
      places: rows,
      ids_per_shard: 1,
      bound: 1,
      request: vec![vec![Val::ONE; 20]],
      code_to_bus: FxHashMap::default(),
      bus_to_code: FxHashMap::default(),
      circuits: vec![],
      templates: vec![],
      compact: vec![],
      artifact_blake3: None,
      kind: Tiling2LayoutKind::SingleCircuit(SingleCircuitSpec {
        rows,
        main_width: 2,
        fixed_width: 1,
        constituents: Vec::new(),
        circuit: ParsedCircuit {
          main_width: 2,
          fixed_width: 1,
          constraints: vec![Expr::main(0) - Expr::main(1)],
          lookups: Vec::new(),
        },
      }),
    };
    let mk_fixed = || {
      Tiling2FixedMatrices::SingleCircuit(RowMajorMatrix::new(
        (0..rows as u64).map(Val::from_u64).collect(),
        1,
      ))
    };
    for profiles in [
      [
        OuterFriParams::COMPACT_400KB_BALANCED,
        OuterFriParams::COMPACT_400KB_FAST,
        OuterFriParams::ULTRA_COMPACT_400KB_ZK,
      ],
      [
        OuterFriParams::COMPACT_400KB_BALANCED_LB5,
        OuterFriParams::COMPACT_400KB_FAST_LB5,
        OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5,
      ],
    ] {
      for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
        let base_cfg = Tiling2OuterConfig {
          keep_prover_key: true,
          enforce_security_floor: true,
          ..Tiling2OuterConfig::new(mode, profiles[0])
        };
        let base = Tiling2OuterBackend::new(mk_layout(), mk_fixed(), base_cfg)
          .expect("base backend");
        for &params in &profiles {
          assert!(base.setup_compatible_with(mode, params));
          let reused_vk = base.verifying_key_bytes_for(params).unwrap();
          let fresh_cfg = Tiling2OuterConfig {
            keep_prover_key: true,
            enforce_security_floor: true,
            ..Tiling2OuterConfig::new(mode, params)
          };
          let fresh =
            Tiling2OuterBackend::new(mk_layout(), mk_fixed(), fresh_cfg)
              .expect("fresh backend");
          assert_eq!(reused_vk, fresh.verifying_key_bytes().unwrap());
          assert_eq!(base.vk_digest(), fresh.vk_digest());
          assert_eq!(base.preprocessed_roots(), fresh.preprocessed_roots());
          assert_eq!(base.min_log_degree_for(params), fresh.min_log_degree());
          // Verify compact outer VK round-trip decoding at full production floor.
          let verifier = Tiling2PinnedVkVerifier::from_vk_bytes(
            mode,
            params,
            reused_vk,
            base.layout().claim_shape().unwrap(),
            true,
          )
          .expect("pinned VK decode");
          assert_eq!(verifier.system_vk_digest(), base.vk_digest());
        }
        // Incompatible blowup must be rejected.
        let diff_blowup = OuterFriParams { log_blowup: 2, ..profiles[0] };
        assert!(!base.setup_compatible_with(mode, diff_blowup));
        assert!(base.verifying_key_bytes_for(diff_blowup).is_err());
      }
    }
  }
}
